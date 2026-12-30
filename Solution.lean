module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

section
/-! Dyadic Mahler products. The residue argument uses integral row and
column scalings to avoid choosing a basis over a localization. -/
namespace Dyadic
noncomputable section
open Matrix Polynomial Finset
open scoped Classical
abbrev F := ZMod 2
def Pow (x : ℕ) := ∃ k : ℕ, x = 2^k
def bit (x : ℕ) : F := if Pow x then 1 else 0
def base (m x : ℕ) : F := if m ∣ x then bit (x/m) else 0

lemma baseMul {m : ℕ} (hm : 0 < m) (x : ℕ) : base m (m*x) = bit x := by
  simp [base,Nat.mul_div_cancel_left _ hm]

lemma lastPow (n d : ℕ) (hn : 0 < n) (hd : d ≤ 1) :
    ∃ L, bit (L-d) ≠ 0 ∧ n < L ∧ L ≤ 2*n ∧
      ∀ j, d ≤ j → bit (j-d) ≠ 0 → j ≤ 2*n → j ≠ L → 2*j ≤ L+d := by
  have hex : ∃ k : ℕ, n < 2^k+d := ⟨n,by have := Nat.lt_two_pow_self (n:=n); omega⟩
  let k := Nat.find hex
  have hk : n < 2^k+d := Nat.find_spec hex
  have ub : 2^k+d ≤ 2*n := by
    cases he : k with
    | zero => simp; omega
    | succ u =>
      have : ¬ n < 2^u+d := Nat.find_min hex (show u < k by omega)
      rw [pow_succ]; omega
  refine ⟨_, ?_, hk, ub, ?_⟩
  · rw [Nat.add_sub_cancel,bit,if_pos (show Pow (2^k) from ⟨_,rfl⟩)]; exact one_ne_zero
  intro j hj hj' hle hne
  obtain ⟨e,he⟩ : Pow (j-d) := by
    by_contra h; simp [bit,h] at hj'
  rcases lt_trichotomy e k with lt|eq|gt
  · have := Nat.pow_le_pow_right (n:=2) (by decide) (show e+1 ≤ k by omega)
    rw [pow_succ] at this; omega
  · subst e; omega
  · have := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1 ≤ e by omega)
    rw [pow_succ] at this; omega

/-- Nonsingularity of both lacunary minors by outer anti-diagonal elimination. -/
lemma strip (n d : ℕ) (hd : d ≤ 1) (x : ℕ → F)
    (rows : ∀ i, 1 ≤ i → i ≤ n →
      ∑ j ∈ range n, bit (i+(j+1)-d) * x (j+1) = 0) :
    ∀ j, 1 ≤ j → j ≤ n → x j = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · intro j hj hjn; omega
    obtain ⟨L,hL,hLn,hLn',gap⟩ := lastPow n d (by omega) hd
    let m := L-n-1
    have hm : m < n := by omega
    have force : ∀ j, m < j → j ≤ n →
        (∀ k, 1 ≤ k → k ≤ n → k ≠ j → bit (L-j+k-d) ≠ 0 → x k = 0) → x j = 0 := by
      intro j hj hjn hf
      have h := rows (L-j) (by omega) (by omega)
      rw [sum_eq_single_of_mem (j-1) (mem_range.mpr (by omega))] at h
      · rw [show j-1+1=j by omega, show L-j+j=L by omega] at h
        exact (mul_eq_zero.mp h).resolve_left hL
      · intro k hk hkj
        have := mem_range.mp hk
        by_cases ha : bit (L-j+(k+1)-d) = 0
        · exact mul_eq_zero_of_left ha _
        exact mul_eq_zero_of_right _ (hf _ (by omega) (by omega) (by omega) ha)
    have small : ∀ j, m < j → j ≤ n → 2*j ≤ L → x j = 0 := by
      intro j hj hjn hhalf
      apply force j hj hjn
      intro k hk hkn hne ha
      have := gap _ (by omega : d ≤ L-j+k) ha (by omega) (by omega)
      omega
    have inner : ∀ j, 1 ≤ j → j ≤ m → x j = 0 := by
      apply ih m hm
      intro i hi him
      rw [← rows i hi (by omega)]
      apply sum_subset (range_mono hm.le)
      intro k hkn hkm
      simp only [mem_range] at hkn hkm
      by_cases ha : bit (i+(k+1)-d) = 0
      · exact mul_eq_zero_of_left ha _
      have := gap _ (by omega : d ≤ i+(k+1)) ha (by omega) (by omega)
      exact mul_eq_zero_of_right _ (small _ (by omega) (by omega) (by omega))
    intro j hj hjn
    by_cases hjm : j ≤ m
    · exact inner j hj hjm
    apply force j (by omega) hjn
    intro k hk hkn hne ha
    by_cases hkm : k ≤ m
    · exact inner k hk hkm
    have := gap _ (by omega : d ≤ L-j+k) ha (by omega) (by omega)
    exact small k (by omega) hkn (by omega)

lemma unit (n b : ℕ) (hb : b = 1 ∨ b = 2) (x : ℕ → F)
    (rows : ∀ i < n, ∑ j ∈ range n, bit (i+j+b) * x j = 0) :
    ∀ j < n, x j = 0 := by
  intro j hj
  have aux : ∀ i, 1 ≤ i → i ≤ n →
      ∑ k ∈ range n, bit (i+(k+1)-(2-b)) * x (k+1-1) = 0 := by
    intro i hi hin
    rw [← rows (i-1) (by omega)]
    apply sum_congr rfl
    intro k _
    rw [show i+(k+1)-(2-b) = i-1+k+b by omega,Nat.add_sub_cancel]
  exact strip n (2-b) (by omega) (fun k => x (k-1)) aux (j+1) (by omega) (by omega)


variable {m n s e : ℕ}

lemma slice {a q r j : ℕ} (hm : 0 < m) (ha : a < m) (hr : r ≤ m) :
    a + m*j < m*q+r ↔ j < q + if a < r then 1 else 0 := by
  rcases lt_trichotomy j q with h|h|h
  · have := Nat.mul_le_mul_left m (show j+1 ≤ q by omega)
    rw [Nat.mul_succ] at this
    omega
  · subst j; split <;> omega
  · have := Nat.mul_le_mul_left m (show q+1 ≤ j by omega)
    rw [Nat.mul_succ] at this
    split <;> omega

/-- After deleting the first s indices, residue partners have equal sizes.
The new offset is 2s+e+1 and the final incomplete period has length k or zero. -/
lemma minorCore {q r k : ℕ} (hm : 0 < m) (hk : k ≤ m) (hr : r = 0 ∨ r = k)
    (x : ℕ → F)
    (rows : ∀ i < m*q+r,
      ∑ j ∈ range (m*q+r), base m (i+j+(m-k)+1) * x j = 0) :
    ∀ j < m*q+r, x j = 0 := by
  intro j hj
  let b := j%m
  have hb : b < m := Nat.mod_lt _ hm
  have hr' : r ≤ m := by omega
  obtain ⟨a,d,ha,hd,had,hsize⟩ :
      ∃ a d : ℕ, a < m ∧ (d = 1 ∨ d = 2) ∧
        a+b+(m-k)+1 = m*d ∧ (a < r ↔ b < r) := by
    by_cases h : b < k
    · exact ⟨k-1-b,1,by omega,Or.inl rfl,by omega,by omega⟩
    · exact ⟨k+m-1-b,2,by omega,Or.inr rfl,by omega,by omega⟩
  let H := q + if b < r then 1 else 0
  have ker : ∀ p < H,
      ∑ t ∈ range H, bit (p+t+d) * x (b+m*t) = 0 := by
    intro p hp
    have ip : a+m*p < m*q+r := (slice hm ha hr').mpr (by rwa [if_congr hsize rfl rfl])
    rw [←rows _ ip]
    let f (t : ℕ) := b+m*t
    have inj : Function.Injective f := fun u v eq =>
      Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel eq)
    have sub : (range H).image f ⊆ range (m*q+r) := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr ((slice hm hb hr').mpr (mem_range.mp ht))
    have step (t : ℕ) : a+m*p+f t+(m-k)+1 = m*(p+t+d) := by
      dsimp [f]
      rw [_root_.mul_add,_root_.mul_add,←had]; omega
    refine Eq.trans ?_ (sum_subset sub ?_)
    · rw [sum_image inj.injOn]
      apply sum_congr rfl
      intro t _
      rw [step,baseMul hm]
    · intro z hz hne
      have nd : ¬m ∣ a+m*p+z+(m-k)+1 := by
        intro h
        have h1 : m ∣ a+m*p+b+(m-k)+1 := ⟨p+d,by simpa [f] using step 0⟩
        have eq : z ≡ b [MOD m] := by
          apply Nat.ModEq.add_left_cancel' (a+m*p+(m-k)+1)
          apply (Nat.modEq_zero_iff_dvd.mpr _).trans (Nat.modEq_zero_iff_dvd.mpr _).symm
          · rwa [show a+m*p+(m-k)+1+z=a+m*p+z+(m-k)+1 by omega]
          · rwa [show a+m*p+(m-k)+1+b=a+m*p+b+(m-k)+1 by omega]
        change z % m = b % m at eq
        rw [Nat.mod_eq_of_lt hb] at eq
        have rep : b+m*(z/m)=z := by rw [←eq]; exact Nat.mod_add_div z m
        exact hne (mem_image.mpr ⟨z/m,mem_range.mpr ((slice hm hb hr').mp
          (by rw [rep]; exact mem_range.mp hz)), rep⟩)
      simp [base,nd]
  have rep : b+m*(j/m) = j := Nat.mod_add_div j m
  have bound : j/m < H := (slice hm hb hr').mp (by rwa [rep])
  simpa only [rep] using unit H d hd (fun t => x (b+m*t)) ker _ bound

structure Layout (m n e s : ℕ) : Prop where
  pos : 0 < m
  off : e ≤ 1
  room : s+s+e ≤ m
  size : s = min (n%m) (m-e-n%m)
  fit : n%m+e ≤ m

lemma trimmed (h : Layout m n e s) (x : ℕ → F) (low : ∀ j < s, x j = 0)
    (rows : ∀ i < n, s ≤ i → ∑ j ∈ range n, base m (i+j+e+1) * x j = 0) :
    ∀ j < n, x j = 0 := by
  let k := m-(s+s+e)
  have room := h.room
  have size := h.size
  have fit := h.fit
  have div := Nat.mod_add_div n m
  have eq : n = s+(m*(n/m)+(n%m-s)) := by omega
  have core := minorCore (k:=k) (q:=n/m) (r:=n%m-s) h.pos (by omega)
    (by omega) (fun j => x (s+j))
  intro j hj
  by_cases lt : j < s
  · exact low j lt
  have row : ∀ i < m*(n/m)+(n%m-s),
      ∑ z ∈ range (m*(n/m)+(n%m-s)), base m (i+z+(m-k)+1) * x (s+z) = 0 := by
    intro i hi
    have t := rows (s+i) (by omega) (by omega)
    conv at t => lhs; arg 1; arg 1; rw [eq]
    rw [sum_range_add,sum_eq_zero (s:=range s)
      (fun z hz => mul_eq_zero_of_right _ (low _ (mem_range.mp hz))),_root_.zero_add] at t
    rw [←t]
    apply sum_congr rfl
    intro z _
    rw [show i+z+(m-k)+1 = s+i+(s+z)+e+1 by omega]
  have t := core row (j-s) (by omega)
  rwa [Nat.add_sub_of_le (by omega : s ≤ j)] at t


def U (m s j : ℕ) := j%m < s
def V (m e s i : ℕ) := i%m+e < m ∧ m ≤ i%m+e+s
def pick (p : ℕ → Prop) (x : ℕ → F) (i : ℕ) := if p i then x i else 0
def A (m e i j : ℕ) := base m (i+j+e+1)
def B (e i j : ℕ) := bit (i+j+e+1)
def act (n : ℕ) (D : ℕ → ℕ → F) (x : ℕ → F) (i : ℕ) :=
  ∑ j ∈ range n, D i j * x j

lemma matchUV (h : Layout m n e s) (i j : ℕ) (d : m ∣ i+j+e+1) :
    V m e s i ↔ U m s j := by
  have ht := h.room
  have hi := Nat.mod_lt i h.pos
  have hj := Nat.mod_lt j h.pos
  have small : m ∣ i%m+j%m+e+1 := by
    exact Nat.modEq_zero_iff_dvd.mp
      ((((Nat.mod_modEq i m).add (Nat.mod_modEq j m)).add_right e).add_right 1 |>.trans
        (Nat.modEq_zero_iff_dvd.mpr d))
  obtain ⟨k,hk⟩ := small
  have b : k=1 ∨ k=2 := by
    by_cases h0 : k=0
    · simp [h0] at hk
    by_contra! hne
    have := Nat.mul_le_mul_left m (show 3 ≤ k by omega)
    have := h.off
    omega
  unfold U V
  rcases b with rfl|rfl
  · rw [_root_.mul_one] at hk; omega
  · omega

lemma disj (h : Layout m n e s) {i : ℕ} (u : U m s i) : ¬ V m e s i := by
  have := h.room
  unfold U at u
  unfold V
  omega

lemma initial (h : Layout m n e s) {i : ℕ} (hi : i < s) : U m s i := by
  have := h.room
  rwa [U,Nat.mod_eq_of_lt (by omega : i < m)]

lemma onU (h : Layout m n e s) (x : ℕ → F) (i : ℕ) :
    act n (A m e) (pick (U m s) x) i =
      if V m e s i then act n (A m e) x i else 0 := by
  unfold act
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases d : m ∣ i+j+e+1
  · rw [matchUV h i j d]; simp [pick,mul_ite]
  · simp [A,base,d]

lemma onV (h : Layout m n e s) (x : ℕ → F) (i : ℕ) :
    act n (A m e) (pick (V m e s) x) i =
      if U m s i then act n (A m e) x i else 0 := by
  unfold act
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases d : m ∣ i+j+e+1
  · rw [←matchUV h j i (by rwa [_root_.add_comm j i])]; simp [pick,mul_ite]
  · simp [A,base,d]

lemma symmAct (n : ℕ) (D : ℕ → ℕ → F) (sym : ∀ i j, D i j = D j i)
    (x y : ℕ → F) :
    ∑ i ∈ range n, x i * act n D y i = ∑ i ∈ range n, y i * act n D x i := by
  simp only [act,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sym j i]; ring

lemma diag (n : ℕ) (D : ℕ → ℕ → F) (sym : ∀ i j, D i j = D j i) (x : ℕ → F) :
    ∑ i ∈ range n, x i * act n D x i =
    ∑ i ∈ range n, x i * (D i i * x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let r := x n * act n D x n
    have step (i : ℕ) : act (n+1) D x i = act n D x i + D i n * x n := by
      simp only [act,sum_range_succ]
    rw [sum_range_succ,sum_range_succ]
    simp only [step,_root_.mul_add,sum_add_distrib,ih]
    have eq : ∑ i ∈ range n, x i * (D i n * x n) = r := by
      unfold r act
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sym i n]; ring
    rw [eq]
    have dbl : r + r = 0 := by rw [←two_mul,show (2:F)=0 by decide,zero_mul]
    change _ + r + (r + _) = _
    rw [←_root_.add_assoc,_root_.add_assoc _ r r,dbl,_root_.add_zero]

lemma high (h : Layout m n e s) (pm : Pow m) {i j : ℕ}
    (hi : U m s i) (hj : U m s j) (big : s ≤ i ∨ s ≤ j) :
    B e i j = 0 := by
  have room := h.room
  unfold U at hi hj
  have le : m ≤ i+j+e+1 := by
    by_cases a : i < m
    · rw [Nat.mod_eq_of_lt a] at hi
      by_cases b : j < m
      · rw [Nat.mod_eq_of_lt b] at hj; omega
      omega
    omega
  unfold B bit
  refine if_neg ?_
  rintro ⟨t,ht⟩
  have dvd : m ∣ i+j+e+1 := by
    obtain ⟨k,hk⟩ := pm
    rw [hk,ht]
    apply pow_dvd_pow
    by_contra! lt
    have := Nat.pow_lt_pow_right (a:=2) (by decide) lt
    omega
  exact disj h hi ((matchUV h i j dvd).mpr hj)

end
end Dyadic
end

section
namespace Dyadic
noncomputable section
open Matrix Polynomial Finset
open scoped Classical
variable {m n s e : ℕ}

lemma lts (h : Layout m n e s) : s ≤ n := by
  have := Nat.mod_le n m
  have := h.size
  omega

lemma residual (h : Layout m n e s) (pm : Pow m ∨ (m = 3 ∧ e = 0))
    (x : ℕ → F)
    (rows : ∀ i < n, act n (A m e) x i +
      (if V m e s i then 0 else act n (B e) (pick (U m s) x) i) = 0) :
    ∀ j < n, x j = 0 := by
  let y := pick (U m s) x
  let z := pick (V m e s) x
  have hy : ∀ i < n, act n (A m e) y i = 0 := by
    intro i hi
    rw [show y = _ from rfl,onU h]
    split
    · rename_i v; simpa [v] using rows i hi
    · rfl
  have ys : ∀ i < s, y i = x i := by
    intro i hi; simp [y,pick,initial h hi]
  have dy : ∀ j < s, x j = 0 := by
    rcases pm with pm | ⟨rfl,rfl⟩
    · have eq (i : ℕ) (u : U m s i) (hi : i < n) :
          act n (A m e) z i + act n (B e) y i = 0 := by
        rw [show z = _ from rfl,onV h,if_pos u]
        simpa [disj h u] using rows i hi
      have drop (i j : ℕ) (ui : U m s i) (sij : s ≤ i ∨ s ≤ j) :
          B e i j * y j = 0 := by
        by_cases uj : U m s j
        · rw [high h pm ui uj sij,zero_mul]
        · simp [y,pick,uj]
      have zv : ∀ j < n, z j = 0 := by
        apply trimmed h
        · intro j hj; simp [z,pick,disj h (initial h hj)]
        intro i hi si
        change act n (A m e) z i = 0
        by_cases u : U m s i
        · have hb : act n (B e) y i = 0 := sum_eq_zero (fun j _ => drop i j u (.inl si))
          simpa [hb] using eq i u hi
        · rw [show z = _ from rfl,onV h,if_neg u]
      apply unit s (e+1) (by have := h.off; omega)
      intro i hi
      have ha : act n (A m e) z i = 0 :=
        sum_eq_zero (fun j hj => mul_eq_zero_of_right _ (zv _ (mem_range.mp hj)))
      have hb := eq i (initial h hi) (hi.trans_le (lts h))
      rw [ha,_root_.zero_add] at hb
      rw [←hb]
      unfold act
      refine Eq.trans ?_ (sum_subset (range_mono (lts h)) ?_)
      · apply sum_congr rfl
        intro j hj
        rw [ys j (mem_range.mp hj), B,_root_.add_assoc (i+j)]
      · intro j _ hj
        exact drop i j (initial h hi) (.inr (le_of_not_gt (mt mem_range.mpr hj)))
    · intro j hj
      have room := h.room
      have j0 : j = 0 := by omega
      subst j
      have prod : ∑ i ∈ range n, y i * act n (B 0) y i = 0 := by
        have sy := symmAct n (A 3 0) (fun i j => by rw [A,A,_root_.add_comm i j]) y x
        rw [sum_eq_zero (s:=range n) (f:=fun i => x i * act n (A 3 0) y i)
          (fun i hi => mul_eq_zero_of_right _ (hy _ (mem_range.mp hi)))] at sy
        rw [← _root_.zero_add (∑ i ∈ range n, y i * act n (B 0) y i),←sy,←sum_add_distrib,sy]
        apply sum_eq_zero
        intro i hi
        rw [←_root_.mul_add]
        by_cases ui : U 3 s i
        · exact mul_eq_zero_of_right _ (by simpa [disj h ui] using rows i (mem_range.mp hi))
        · simp [y,pick,ui]
      rw [diag n _ (fun i j => by rw [B,B,_root_.add_comm i j]),sum_eq_single_of_mem 0
        (mem_range.mpr (hj.trans_le (lts h)))] at prod
      · have b : B 0 0 0 = 1 := if_pos (show Pow 1 from ⟨0,rfl⟩)
        rw [ys 0 hj,b,_root_.one_mul] at prod
        exact mul_self_eq_zero.mp prod
      · intro i _ ne
        have no : ¬Pow (i+i+0+1) := by
          rintro ⟨_|k,e⟩
          · simp at e; omega
          · rw [pow_succ] at e; omega
        simp [B,bit,no]
  have dropY : ∀ j < n, y j = 0 :=
    trimmed h y (fun j hj => (ys j hj).trans (dy j hj)) (fun i hi _ => hy i hi)
  apply trimmed h x dy
  intro i hi _
  have byz : act n (B e) (pick (U m s) x) i = 0 :=
    sum_eq_zero (fun j hj => mul_eq_zero_of_right _ (dropY _ (mem_range.mp hj)))
  change act n (A m e) x i = 0
  simpa only [byz,ite_self,_root_.add_zero] using rows i hi


def mass (d : ℤ) (p : ℕ → Prop) (i : ℕ) := if p i then d else 1

lemma period (d : ℤ) (p : ℕ → Prop) (per : ∀ i, p (m+i) ↔ p i) (q r : ℕ) :
    ∏ i ∈ range (m*q+r), mass d p i =
      (∏ i ∈ range m, mass d p i)^q * ∏ i ∈ range r, mass d p i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,_root_.add_comm (m*q) m,_root_.add_assoc,prod_range_add,
      show (fun i => mass d p (m+i)) = mass d p from funext (fun i => by simp [mass,per]),
      ih,pow_succ']
    ring

lemma masses (h : Layout m n e s) (d : ℤ) :
    ∏ i ∈ range n, mass d (U m s) i =
      (∏ i ∈ range n, mass d (V m e s) i) * d^s := by
  have room := h.room
  have sz := h.size
  have rem := Nat.mod_lt n h.pos
  have pu (i : ℕ) : U m s (m+i) ↔ U m s i := by simp [U,Nat.add_mod_left]
  have pv (i : ℕ) : V m e s (m+i) ↔ V m e s i := by simp [V,Nat.add_mod_left]
  have u (r : ℕ) (lo : s ≤ r) (hi : r ≤ m) :
      ∏ i ∈ range r, mass d (U m s) i = d^s := by
    conv => lhs; arg 1; arg 1; rw [←Nat.add_sub_of_le lo]
    rw [prod_range_add]
    have first : ∏ i ∈ range s, mass d (U m s) i = ∏ _i ∈ range s, d := by
      apply prod_congr rfl
      intro i hi'
      exact if_pos (initial h (mem_range.mp hi'))
    rw [first,prod_const,card_range,prod_eq_one, _root_.mul_one]
    intro i hi'
    have := mem_range.mp hi'
    exact if_neg (by unfold U; rw [Nat.mod_eq_of_lt (by omega : s+i<m)]; omega)
  have v (r : ℕ) (lo : r+e+s ≤ m) :
      ∏ i ∈ range r, mass d (V m e s) i = 1 := by
    apply prod_eq_one
    intro i hi
    have := mem_range.mp hi
    exact if_neg (by unfold V; rw [Nat.mod_eq_of_lt (by omega : i<m)]; omega)
  have full : ∏ i ∈ range m, mass d (V m e s) i = d^s := by
    let a := m-e-s
    conv => lhs; arg 1; arg 1; rw [show m = a+(s+e) by omega]
    rw [prod_range_add,v a (by omega),_root_.one_mul,prod_range_add]
    have mid : (∏ i ∈ range s, mass d (V m e s) (a+i)) = ∏ _i ∈ range s, d := by
      apply prod_congr rfl
      intro i hi
      have := mem_range.mp hi
      exact if_pos (by unfold V; rw [Nat.mod_eq_of_lt (by omega : a+i<m)]; omega)
    rw [mid,prod_const,card_range,prod_eq_one,_root_.mul_one]
    intro i hi
    have := mem_range.mp hi
    exact if_neg (by unfold V; rw [Nat.mod_eq_of_lt (by omega : a+(s+i)<m)]; omega)
  have eq : n = m*(n/m)+n%m := by rw [_root_.add_comm,Nat.mod_add_div]
  conv => lhs; arg 1; arg 1; rw [eq]
  conv => rhs; lhs; arg 1; arg 1; rw [eq]
  rw [period d _ pu,period d _ pv,u m (by omega) le_rfl,u _ (by omega) (by omega),
    full,v _ (by have := h.fit; omega),_root_.mul_one]

def mat (n : ℕ) (T : ℕ → ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => T i.val j.val

def reduced (m e s i j : ℕ) : F :=
  A m e i j + if V m e s i then 0 else if U m s j then B e i j else 0

lemma oddDet (h : Layout m n e s) (pm : Pow m ∨ (m = 3 ∧ e = 0))
    (W : ℕ → ℕ → ℤ) (hw : ∀ i j, (W i j : F) = reduced m e s i j) :
    ((mat n W).det : F) ≠ 0 := by
  let f := Int.castRingHom F
  change f (mat n W).det ≠ 0
  rw [RingHom.map_det]
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let x (j : ℕ) := if h : j < n then v ⟨j,h⟩ else 0
  have hx (j : Fin n) : x j.val = v j := by simp [x]
  apply hv
  funext j
  rw [Pi.zero_apply,←hx]
  refine residual h pm x ?_ j j.isLt
  intro i hi
  have row : ∑ t ∈ range n, reduced m e s i t * x t = 0 := by
    rw [←Fin.sum_univ_eq_sum_range (fun t => reduced m e s i t * x t)]
    have r := congrFun hz ⟨i,hi⟩
    simpa [mulVec,dotProduct,f,mat,hw,hx] using r
  unfold act
  conv => rhs; rw [←row]
  by_cases vi : V m e s i
  · simp [reduced,vi]
  · rw [if_neg vi,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases ut : U m s t <;> simp [reduced,vi,pick,ut,_root_.add_mul]

/-- Divide the U columns after multiplying the V rows. The quotient is integral
because the base matrix has exact zeros outside the paired residues. -/
lemma scale (h : Layout m n e s) (pm : Pow m ∨ (m = 3 ∧ e = 0))
    (d : ℤ) (nz : d ≠ 0) (even : (d : F) = 0)
    (C D : ℕ → ℕ → ℤ)
    (off : ∀ i j, ¬m ∣ i+j+e+1 → C i j = 0)
    (c : ∀ i j, (C i j : F) = A m e i j)
    (b : ∀ i j, (D i j : F) = B e i j) :
    ∃ z : ℤ, (z : F) ≠ 0 ∧ (mat n (fun i j => C i j + d*D i j)).det = d^s * z := by
  let T (i j : ℕ) := C i j + d*D i j
  let W (i j : ℕ) :=
    if V m e s i then (if U m s j then T i j else d*T i j)
    else (if U m s j then D i j else T i j)
  have z1 (i j : ℕ) (v : V m e s i) (u : ¬U m s j) : C i j = 0 :=
    off i j (fun hd => u ((matchUV h i j hd).mp v))
  have z2 (i j : ℕ) (v : ¬V m e s i) (u : U m s j) : C i j = 0 :=
    off i j (fun hd => v ((matchUV h i j hd).mpr u))
  refine ⟨(mat n W).det,oddDet h pm W ?_,?_⟩
  · intro i j
    rw [reduced,←c,←b]
    by_cases v : V m e s i <;> by_cases u : U m s j
    · simp [W,v,u,T,even]
    · simp [W,v,u,T,even,z1 i j v u]
    · simp [W,v,u,T,z2 i j v u]
    · simp [W,v,u,T,even]
  · have eq : (Matrix.of fun i j : Fin n => mass d (V m e s) i.val * mat n T i j) =
        (Matrix.of fun i j : Fin n => mass d (U m s) j.val * mat n W i j) := by
      ext i j
      by_cases v : V m e s i.val <;> by_cases u : U m s j.val
      · simp [mass,mat,W,v,u]
      · simp [mass,mat,W,v,u]
      · simp [mass,mat,W,v,u,T,z2 _ _ v u]
      · simp [mass,mat,W,v,u]
    have t := congrArg Matrix.det eq
    rw [det_mul_column,det_mul_row,Fin.prod_univ_eq_prod_range,Fin.prod_univ_eq_prod_range,
      masses h,_root_.mul_assoc] at t
    refine mul_left_cancel₀ ?_ t
    apply prod_ne_zero_iff.mpr
    intro i _
    unfold mass; split <;> simp [nz]


end
end Dyadic
end

section
/-! Han, arXiv:2612.42464v1, Part A, Conjecture 2.3.
The determinant after normalization is treated by stripping its outer
anti-diagonal. This avoids any appeal to a precomputed determinant. -/
namespace Han
open Matrix Polynomial Finset
noncomputable section

def Hit (j : ℕ) : Prop := j = 2 ∨ ∃ e : ℕ, j = 3 * 2 ^ e

/-- Select the last supported anti-diagonal in an n by n matrix. -/
lemma lastHit (n : ℕ) (hn : 0 < n) :
    ∃ L, Hit L ∧ n < L ∧ L ≤ 2*n ∧
      ∀ j, Hit j → j ≤ 2*n → j ≠ L → j = 2 ∨ 2*j ≤ L := by
  by_cases hn1 : n = 1
  · subst n
    refine ⟨2, Or.inl rfl, by decide, by decide, ?_⟩
    rintro j (h | ⟨e, rfl⟩) hj hne
    · exact Or.inl h
    · have hp := Nat.lt_two_pow_self (n := e)
      omega
  have hex : ∃ e : ℕ, n < 3 * 2 ^ e := ⟨n, by have := Nat.lt_two_pow_self (n := n); omega⟩
  let k := Nat.find hex
  have hk : n < 3 * 2 ^ k := Nat.find_spec hex
  have hL : 3 * 2 ^ k ≤ 2*n := by
    cases he : k with
    | zero => simp; omega
    | succ u =>
      have hp : ¬ n < 3 * 2 ^ u := Nat.find_min hex (show u < k by omega)
      rw [pow_succ]
      omega
  refine ⟨_, Or.inr ⟨k, rfl⟩, hk, hL, ?_⟩
  rintro j (h | ⟨e, rfl⟩) hj hne
  · exact Or.inl h
  rcases lt_trichotomy e k with h | h | h
  · have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show e+1 ≤ k by omega)
    rw [pow_succ] at hh
    exact Or.inr (by omega)
  · exact (hne (by rw [h])).elim
  · have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ e by omega)
    rw [pow_succ] at hh
    omega

/-- Entries are indexed from 1. First force the inner half of the outer
strip, recurse on the leading square, then force the other half. -/
lemma kernel (n : ℕ) (a x : ℕ → ZMod 3)
    (supp : ∀ t, 2 ≤ t → t ≤ 2*n → (a t ≠ 0 ↔ Hit t))
    (rows : ∀ i, 1 ≤ i → i ≤ n → ∑ j ∈ range n, a (i+(j+1)) * x (j+1) = 0) :
    ∀ j, 1 ≤ j → j ≤ n → x j = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · intro j hj hjn; omega
    obtain ⟨L,hL,hLn,hLn',gap⟩ := lastHit n (by omega)
    let m := L-n-1
    have hm : m < n := by omega
    have pivot : a L ≠ 0 := (supp L (by omega) hLn').mpr hL
    have force : ∀ j, m < j → j ≤ n →
        (∀ k, 1 ≤ k → k ≤ n → k ≠ j → a ((L-j)+k) ≠ 0 → x k = 0) → x j = 0 := by
      intro j hj hjn hf
      have h := rows (L-j) (by omega) (by omega)
      rw [sum_eq_single_of_mem (j-1) (mem_range.mpr (by omega))] at h
      · rw [show j-1+1=j by omega, show L-j+j=L by omega] at h
        exact (mul_eq_zero.mp h).resolve_left pivot
      · intro k hk hkj
        have := mem_range.mp hk
        by_cases ha : a (L-j+(k+1)) = 0
        · exact mul_eq_zero_of_left ha _
        exact mul_eq_zero_of_right _ (hf _ (by omega) (by omega) (by omega) ha)
    have small : ∀ j, m < j → j ≤ n → 2*j ≤ L → x j = 0 := by
      intro j hj hjn hhalf
      apply force j hj hjn
      intro k hk hkn hne ha
      have ht := (supp _ (by omega : 2 ≤ L-j+k) (by omega)).mp ha
      have hg := gap _ ht (by omega) (by omega)
      rcases hg with he | he
      · by_cases hl : L = 2
        · omega
        omega
      · omega
    have inner : ∀ j, 1 ≤ j → j ≤ m → x j = 0 := by
      apply ih m hm (fun t ht ht' => supp t ht (by omega))
      intro i hi him
      rw [← rows i hi (by omega)]
      apply sum_subset (range_mono hm.le)
      intro k hkn hkm
      simp only [mem_range] at hkn hkm
      by_cases ha : a (i+(k+1)) = 0
      · exact mul_eq_zero_of_left ha _
      have ht := (supp _ (by omega : 2 ≤ i+(k+1)) (by omega)).mp ha
      have hg := gap _ ht (by omega) (by omega)
      exact mul_eq_zero_of_right _ (small _ (by omega) (by omega) (by omega))
    intro j hj hjn
    by_cases hjm : j ≤ m
    · exact inner j hj hjm
    apply force j (by omega) hjn
    intro k hk hkn hne ha
    by_cases hkm : k ≤ m
    · exact inner k hk hkm
    have ht := (supp _ (by omega : 2 ≤ L-j+k) (by omega)).mp ha
    have hg := gap _ ht (by omega) (by omega)
    exact small k (by omega) hkn (by omega)

lemma unit_minor (n : ℕ) (a : ℕ → ZMod 3)
    (supp : ∀ t, 2 ≤ t → t ≤ 2*n → (a t ≠ 0 ↔ Hit t)) :
    (Matrix.of fun i j : Fin n => a (i.val+1+(j.val+1))).det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let x (k : ℕ) := if h : k-1 < n then v ⟨k-1,h⟩ else 0
  have hx (j : Fin n) : x (j.val+1) = v j := by simp [x, j.isLt]
  have rows : ∀ i, 1 ≤ i → i ≤ n → ∑ j ∈ range n, a (i+(j+1)) * x (j+1) = 0 := by
    intro i hi hin
    rw [← Fin.sum_univ_eq_sum_range (fun j => a (i+(j+1)) * x (j+1))]
    have h := congrFun hz ⟨i-1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
      show i-1+1=i by omega] at h
    simpa only [hx] using h
  apply hv
  funext j
  rw [Pi.zero_apply, ← hx]
  exact kernel n a x supp rows _ (by omega) (by omega)

/-- Exactly the integral congruence class modulo nine. -/
def Allowed (ρ : ℤ[X]) : Prop :=
  ρ.coeff 0 = 1 ∧ ∃ q : ℤ[X], ρ = 1 + 6*X + 6*X^3 + 3*X^4 + 9*q

def prodTo (ρ : ℤ[X]) (k : ℕ) : ℤ[X] :=
  ∏ i ∈ range k, ρ.comp (X^(2^i))

def linear (k : ℕ) : ℤ[X] :=
  X^(2^k) + X^(2^(k+1)) - X - X^2 - ∑ i ∈ range k, X^(3 * 2^i)

def change (k : ℕ) : ℤ[X] := -(X^(2^k)) - X^(3*2^k) + X^(4*2^k)

lemma linear_step (k : ℕ) : linear (k+1) = linear k + change k := by
  unfold linear change
  rw [sum_range_succ, show 2^(k+1+1)=4*2^k by rw [pow_succ, pow_succ]; omega]
  ring

lemma expansion {ρ : ℤ[X]} (hρ : Allowed ρ) (k : ℕ) :
    ∃ r : ℤ[X], prodTo ρ k = 1 + 3 * linear k + 9 * r := by
  obtain ⟨_,q,hq⟩ := hρ
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp [prodTo, linear]
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    let s : ℤ[X] := X^(2^k) + X^(3*2^k) + q.comp (X^(2^k))
    have step : ρ.comp (X^(2^k)) = 1 + 3 * change k + 9 * s := by
      rw [hq]
      simp only [add_comp, one_comp, mul_comp, ofNat_comp, X_comp, pow_comp,
        ← pow_mul, Nat.mul_comm (2^k) 3, Nat.mul_comm (2^k) 4]
      unfold change s
      ring
    refine ⟨r + s + linear k * change k + 3 * (linear k*s + r*change k) + 9*r*s, ?_⟩
    rw [show prodTo ρ (k+1) = prodTo ρ k * ρ.comp (X^(2^k)) from prod_range_succ _ _,
        hr, step, linear_step]
    ring

lemma linear_coeff {k t : ℕ} (ht : 2 ≤ t) (hk : t < k) :
    ((linear k).coeff t : ZMod 3) ≠ 0 ↔ Hit t := by
  classical
  have hp := Nat.lt_two_pow_self (n := k)
  have he : t ≠ 2^k := by omega
  have hf : t ≠ 2^(k+1) := by rw [pow_succ]; omega
  have hx : 1 ≠ t := by omega
  unfold linear
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, he, hf, Ne.symm hx, if_false,
    finsetSum_coeff]
  by_cases h : ∃ i : ℕ, t = 3*2^i
  · obtain ⟨i,hi⟩ := h
    have pi := Nat.lt_two_pow_self (n := i)
    have h2 : t ≠ 2 := by omega
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · rw [if_pos hi, if_neg h2]
      exact iff_of_true (by decide) (Or.inr ⟨i,hi⟩)
    · intro j _ hji
      refine if_neg ?_
      intro hji'
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have := Nat.pow_lt_pow_right (a := 2) (by decide) hlt
        omega
      · have := Nat.pow_lt_pow_right (a := 2) (by decide) hgt
        omega
  · rw [sum_eq_zero (fun i _ => if_neg (show t ≠ 3*2^i from fun hi => h ⟨i,hi⟩))]
    unfold Hit
    rw [or_iff_left h]
    by_cases h2 : t = 2
    · rw [if_pos h2]
      exact iff_of_true (by decide) h2
    · rw [if_neg h2]
      exact iff_of_false (by decide) h2

/-- The j-th coefficient of the formal Mahler product, computed at a
certified stabilization index. -/
def g (ρ : ℤ[X]) (j : ℕ) : ℤ := (prodTo ρ (j+1)).coeff j

lemma stable {ρ : ℤ[X]} (h0 : ρ.coeff 0 = 1) (j k : ℕ) (hk : j < k) :
    (prodTo ρ k).coeff j = g ρ j := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have he : ρ.comp (X^(2^k)) = ρ.divX.comp (X^(2^k)) * X^(2^k) + 1 := by
      conv => lhs; rw [← divX_mul_X_add ρ]
      rw [add_comp, mul_comp, X_comp, C_comp, h0, map_one]
    have hlt : ¬ 2^k ≤ j := by have := Nat.lt_two_pow_self (n := k); omega
    rw [show prodTo ρ (k+1) = prodTo ρ k * ρ.comp (X^(2^k)) from prod_range_succ _ _,
      he, _root_.mul_add, _root_.mul_one, ← _root_.mul_assoc, coeff_add, coeff_mul_X_pow', if_neg hlt, _root_.zero_add, ih]

def hankel (ρ : ℤ[X]) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => g ρ (i.val+j.val)).det

/-- Exact order, including the exclusion of zero, in divisibility form. -/
def ExactOrder (p : ℤ) (e : ℕ) (z : ℤ) : Prop :=
  p^e ∣ z ∧ ¬ p^(e+1) ∣ z

lemma order_of_factor {n : ℕ} {u : ℤ} (hu : (u : ZMod 3) ≠ 0) :
    ExactOrder 3 n (3^n * u) := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  rintro ⟨z,hz⟩
  rw [pow_succ, _root_.mul_assoc] at hz
  have he := mul_left_cancel₀ (show (3:ℤ)^n ≠ 0 by positivity) hz
  apply hu
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨z, he⟩

/-- Normalizing every row except the first leaves a first row equal
to the first coordinate vector after reduction. -/
lemma normalize (n : ℕ) (b : ℕ → ℤ)
    (supp : ∀ t, 2 ≤ t → t ≤ 2*n → ((b t : ZMod 3) ≠ 0 ↔ Hit t)) :
    ExactOrder 3 n (Matrix.of fun i j : Fin (n+1) =>
      (if i.val+j.val = 0 then (1:ℤ) else 0) + 3*b (i.val+j.val)).det := by
  let v (i : Fin (n+1)) : ℤ := if i.val = 0 then 1 else 3
  let A := Matrix.of fun i j : Fin (n+1) =>
    if i.val = 0 then (if j.val = 0 then (1:ℤ) else 0) + 3*b j.val else b (i.val+j.val)
  have he : (Matrix.of fun i j : Fin (n+1) =>
      (if i.val+j.val = 0 then (1:ℤ) else 0) + 3*b (i.val+j.val)) =
      (Matrix.of fun i j => v i * A i j) := by
    ext i j
    by_cases h : i = 0
    · simp [v, A, h]
    · simp [v, A, h]
  rw [he, Matrix.det_mul_column, show (∏ i, v i) = 3^n by
    rw [Fin.prod_univ_succ]; simp [v]]
  apply order_of_factor
  let f := Int.castRingHom (ZMod 3)
  change f A.det ≠ 0
  rw [RingHom.map_det, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h3 : (3 : ZMod 3) = 0 := by decide
  have top (j : Fin (n+1)) : (f.mapMatrix A) 0 j = if j.val = 0 then 1 else 0 := by
    by_cases hj : j = 0 <;> simp [f, A, hj, h3]
  have minor : (f.mapMatrix A).submatrix Fin.succ Fin.succ =
      (Matrix.of fun i j : Fin n => (b (i.val+1+(j.val+1)) : ZMod 3)) := by
    ext i j
    simp [f, A]
  simpa only [top, Fin.val_zero, if_true, pow_zero, _root_.one_mul, Fin.succAbove_zero,
    Fin.val_succ, Nat.succ_ne_zero, if_false, mul_zero, zero_mul,
    Finset.sum_const_zero, _root_.add_zero, minor] using
    unit_minor n (fun t => (b t : ZMod 3)) supp

/-- Han, Conjecture 2.3, for arbitrary integral higher perturbations. -/
theorem conjecture23 (ρ : ℤ[X]) (hρ : Allowed ρ) (n : ℕ) (hn : 1 ≤ n) :
    ExactOrder 3 (n-1) (hankel ρ n) := by
  obtain _ | n := n
  · omega
  let k := 2*n+1
  obtain ⟨r, hr⟩ := expansion hρ k
  let b (t : ℕ) := (linear k).coeff t + 3 * r.coeff t
  have hg (t : ℕ) (ht : t ≤ 2*n) :
      g ρ t = (if t = 0 then 1 else 0) + 3 * b t := by
    rw [← stable hρ.1 t k (by omega), hr]
    simp only [coeff_add, coeff_one, coeff_ofNat_mul, b]
    ring
  have supp (t : ℕ) (ht : 2 ≤ t) (ht' : t ≤ 2*n) :
      (b t : ZMod 3) ≠ 0 ↔ Hit t := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    simpa [b, h3] using linear_coeff (k := k) ht (by omega)
  unfold hankel
  have me : (Matrix.of fun i j : Fin (n+1) => g ρ (i.val+j.val)) =
      (Matrix.of fun i j : Fin (n+1) =>
        (if i.val+j.val = 0 then (1:ℤ) else 0) + 3*b (i.val+j.val)) := by
    ext i j
    exact hg _ (by omega)
  rw [me]
  exact normalize n b supp

end
end Han
end

section
namespace Dyadic
noncomputable section
open Matrix Polynomial Finset
open scoped Classical
variable {m n s e : ℕ}

/-- Congruence of integral polynomials with an unrestricted high-order term. -/
def Allowed (ρ : ℤ[X]) (m t u : ℕ) : Prop :=
  ρ.coeff 0 = 1 ∧ ∃ (a c : ℤ) (q : ℤ[X]), Odd a ∧ Odd c ∧
    ρ = 1 + C (2^(t+u)*a)*X + C (2^t*c)*X^m + C (2^(t+u+1))*q

def lac (k : ℕ) : ℤ[X] := ∑ i ∈ range k, X^(2^i)

lemma lacCoeff {k j : ℕ} (hj : j < k) : ((lac k).coeff j : F) = bit j := by
  simp only [lac,finsetSum_coeff,coeff_X_pow,bit]
  by_cases h : Pow j
  · rw [if_pos h]
    obtain ⟨i,rfl⟩ := h
    have := Nat.lt_two_pow_self (n:=i)
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · simp
    intro l _ ne
    have e : 2^i ≠ (2:ℕ)^l := by
      rcases lt_or_gt_of_ne ne with a|a
      · exact (Nat.pow_lt_pow_right (by decide : 1 < 2) a).ne'
      · exact (Nat.pow_lt_pow_right (by decide : 1 < 2) a).ne
    simp [e,Ne.symm e]
  · rw [if_neg h,sum_eq_zero]; simp
    intro i _
    exact if_neg (fun eq => h ⟨i,eq⟩)

lemma e2 {t : ℕ} (ht : 1 ≤ t) : (((2:ℤ)^t : ℤ) : F) = 0 := by
  rw [Int.cast_pow,Int.cast_ofNat,show (2:F)=0 by decide,zero_pow (by omega : t ≠ 0)]

lemma odd1 {a : ℤ} (ha : Odd a) : (a : F) = 1 := by
  obtain ⟨k,rfl⟩ := ha
  simp [show (2:F)=0 by decide]

variable {t u : ℕ} {ρ : ℤ[X]}

lemma expansion (h : Allowed ρ m t u) (ht : 1 ≤ t) (k : ℕ) :
    ∃ R S : ℤ[X],
      Han.prodTo ρ k = 1 + C (2^t)*(expand ℤ m R + C (2^u)*S) ∧
      (∀ j, (R.coeff j : F) = ((lac k).coeff j : F)) ∧
      (∀ j, (S.coeff j : F) = ((lac k).coeff j : F)) := by
  obtain ⟨_,a,c,q,ha,hc,hρ⟩ := h
  induction k with
  | zero => exact ⟨0,0,by simp [Han.prodTo],by simp [lac],by simp [lac]⟩
  | succ k ih =>
    obtain ⟨R,S,hr,r,s⟩ := ih
    let P : ℤ[X] := C c * X^(2^k)
    let Q : ℤ[X] := C a * X^(2^k) + C 2 * expand ℤ (2^k) q
    let W := (expand ℤ m R)*Q + S*(expand ℤ m P) + C (2^u)*S*Q
    have factor : ρ.comp (X^(2^k)) = 1 + C (2^t)*(expand ℤ m P + C (2^u)*Q) := by
      rw [hρ]
      simp only [P,Q,add_comp,mul_comp,C_comp,one_comp,X_comp,pow_comp, map_mul,expand_C,
        map_pow,expand_X,←pow_mul, Nat.mul_comm m (2^k),pow_succ (2:ℤ) (t+u),
        pow_add (2:ℤ) t u,expand_eq_comp_X_pow]
      ring
    refine ⟨R+P+C (2^t)*(R*P),S+Q+C (2^t)*W,?_,?_,?_⟩
    · rw [show Han.prodTo ρ (k+1) = Han.prodTo ρ k * ρ.comp (X^(2^k)) from prod_range_succ _ _,
        hr,factor]
      simp only [map_add,map_mul,expand_C]
      unfold W
      ring
    · intro j
      rw [show lac (k+1) = lac k + X^(2^k) from sum_range_succ _ _]
      simp only [P,coeff_add,coeff_C_mul,Int.cast_add,Int.cast_mul,r,odd1 hc,e2 ht]
      ring
    · intro j
      rw [show lac (k+1) = lac k + X^(2^k) from sum_range_succ _ _]
      simp only [Q,coeff_add,coeff_C_mul,Int.cast_add,Int.cast_mul,s,odd1 ha,e2 ht,
        Int.cast_ofNat,show (2:F)=0 by decide]
      ring

lemma splitCoeff (h : Allowed ρ m t u) (ht : 1 ≤ t) (hm : 0 < m) :
    ∃ a b : ℕ → ℤ, (∀ j, 0 < j → Han.g ρ j = 2^t * (a j + 2^u*b j)) ∧
      (∀ j, ¬m ∣ j → a j = 0) ∧ (∀ j, (a j : F) = base m j) ∧
      (∀ j, (b j : F) = bit j) := by
  choose R S spec r s using expansion h ht
  refine ⟨fun j => (expand ℤ m (R (j+1))).coeff j, fun j => (S (j+1)).coeff j,?_,?_,?_,?_⟩
  · intro j hj
    rw [Han.g,spec,coeff_add,coeff_one,if_neg (by omega : j ≠ 0),_root_.zero_add,
      coeff_C_mul,coeff_add,coeff_C_mul]
  · intro j hj
    dsimp only
    rw [coeff_expand hm,if_neg hj]
  · intro j
    dsimp only
    rw [coeff_expand hm,base]
    split
    · rw [r,lacCoeff (Nat.lt_succ_of_le (Nat.div_le_self j m))]
    · simp
  · intro j; rw [s,lacCoeff (Nat.lt_succ_self _)]


end
end Dyadic
end

section
namespace Dyadic
noncomputable section
open Matrix Polynomial Finset
open scoped Classical
variable {m n s e : ℕ}

variable {t u : ℕ} {ρ : ℤ[X]}

def dist (m n : ℕ) := min (n%m) (m-n%m)

/-- H_n((G-1)/x) uses precisely coefficient i+j+1. -/
def shifted (ρ : ℤ[X]) (n : ℕ) : ℤ :=
  (mat n fun i j => Han.g ρ (i+j+1)).det

lemma order {z : ℤ} (hz : (z : F) ≠ 0) (k : ℕ) : Han.ExactOrder 2 k (2^k*z) := by
  refine ⟨dvd_mul_right _ _,?_⟩
  rintro ⟨a,ha⟩
  rw [pow_succ,_root_.mul_assoc] at ha
  have eq := mul_left_cancel₀ (show (2:ℤ)^k ≠ 0 by positivity) ha
  apply hz
  rw [eq,Int.cast_mul,Int.cast_ofNat,show (2:F)=0 by decide,zero_mul]

lemma extract {T : ℕ → ℕ → ℤ} {z : ℤ} (hz : (z : F) ≠ 0)
    (det : (mat n T).det = ((2:ℤ)^u)^s * z) (t : ℕ) :
    Han.ExactOrder 2 (t*n+u*s) (((2:ℤ)^t) • mat n T).det := by
  rw [det_smul,Fintype.card_fin,det,←_root_.mul_assoc,←pow_mul,←pow_mul,←pow_add]
  exact order hz _

/-- Part C, Conjecture 2.5. -/
theorem conjecture25 (ρ : ℤ[X]) (m t u : ℕ) (pm : m = 3 ∨ Pow m)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (h : Allowed ρ m t u) (n : ℕ) (_hn : 1 ≤ n) :
    Han.ExactOrder 2 (t*n + u*dist m n) (shifted ρ n) := by
  have hm : 0 < m := by
    rcases pm with rfl|⟨k,rfl⟩
    · decide
    · positivity
  have lay : Layout m n 0 (dist m n) := by
    have := Nat.mod_lt n hm
    exact ⟨hm,by decide,by unfold dist; omega,rfl,by omega⟩
  obtain ⟨a,b,cg,off,ca,cb⟩ := splitCoeff h ht hm
  let C₀ (i j : ℕ) := a (i+j+1)
  let D₀ (i j : ℕ) := b (i+j+1)
  obtain ⟨z,hz,det⟩ := scale lay (by tauto) (2^u) (by positivity) (e2 hu) C₀ D₀
    (fun i j => off _) (fun i j => ca _) (fun i j => cb _)
  have he : (mat n fun i j => Han.g ρ (i+j+1)) =
      (2^t : ℤ) • mat n (fun i j => C₀ i j + 2^u * D₀ i j) := by
    ext i j
    exact cg _ (Nat.succ_pos _)
  rw [shifted,he]
  exact extract hz det _

lemma schur (f : ℕ → ℤ) (hf : f 0 = 1) (n : ℕ) :
    (mat (n+1) (fun i j => f (i+j))).det =
    (mat n (fun i j => f (i+j+2) - f (i+1)*f (j+1))).det := by
  let b := Matrix.of fun (_ : Fin 1) (j : Fin n) => f (j.val+1)
  let c := Matrix.of fun (i : Fin n) (_ : Fin 1) => f (i.val+1)
  let d := mat n fun i j => f (i+j+2)
  let e : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm _ _))
  have left (i : Fin 1) : (e (.inl i)).val = 0 := by
    simp [e,Subsingleton.elim i (0 : Fin 1)]
  have right (i : Fin n) : (e (.inr i)).val = i.val+1 := by
    simp [e,_root_.add_comm]
  have eq : (mat (n+1) (fun i j => f (i+j))).submatrix e e = Matrix.fromBlocks 1 b c d := by
    ext i j
    cases i <;> cases j <;> simp [mat,b,c,d,left,right,hf,Matrix.one_apply,
      Subsingleton.elim (_ : Fin 1) 0] ; congr 1; omega
  rw [←Matrix.det_submatrix_equiv_self e,eq,det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [d,mat,b,c,Matrix.mul_apply]

lemma consecutive (hm : 0 < m) (n : ℕ) :
    min (dist m (n+1)) (dist m n) = min (n%m) (m-1-n%m) := by
  have := Nat.mod_lt n hm
  have eq : (n+1)%m = (n%m+1)%m := by rw [Nat.mod_add_mod]
  unfold dist
  rw [eq]
  by_cases lt : n%m+1 < m
  · rw [Nat.mod_eq_of_lt lt]; omega
  · rw [show n%m+1=m by omega,Nat.mod_self]; omega

/-- Part A, Conjecture 2.1. -/
theorem conjecture21 (ρ : ℤ[X]) (m t u : ℕ) (pm : Pow m) (hm4 : 4 ≤ m)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (h : Allowed ρ m t u) (n : ℕ) (hn : 1 ≤ n) :
    Han.ExactOrder 2 (t*(n-1)+u*min (dist m n) (dist m (n-1))) (Han.hankel ρ n) := by
  obtain _|n := n
  · omega
  have hm : 0 < m := by omega
  let s := min (n%m) (m-1-n%m)
  have lay : Layout m n 1 s := by
    have := Nat.mod_lt n hm
    exact ⟨hm,by decide,by unfold s; omega,rfl,by omega⟩
  obtain ⟨a,b,cg,off,ca,cb⟩ := splitCoeff h ht hm
  let C₀ (i j : ℕ) := a (i+j+2) - 2^t * (a (i+1)*a (j+1))
  let D₀ (i j : ℕ) := b (i+j+2) -
    2^t * (a (i+1)*b (j+1) + b (i+1)*a (j+1) + 2^u*b (i+1)*b (j+1))
  have co (i j : ℕ) (nd : ¬m ∣ i+j+1+1) : C₀ i j = 0 := by
    have zero : a (i+1)*a (j+1) = 0 := by
      by_cases di : m ∣ i+1
      · have dj : ¬m ∣ j+1 := fun dj => nd (by rw [show i+j+1+1=i+1+(j+1) by omega]; exact dvd_add di dj)
        rw [off _ dj,mul_zero]
      · rw [off _ di,zero_mul]
    unfold C₀
    rw [zero,off _ nd,mul_zero,sub_zero]
  have cp (i j : ℕ) : (C₀ i j : F) = A m 1 i j := by
    unfold C₀ A
    rw [Int.cast_sub,Int.cast_mul,e2 ht,zero_mul,sub_zero,ca]
  have dp (i j : ℕ) : (D₀ i j : F) = B 1 i j := by
    unfold D₀ B
    rw [Int.cast_sub,Int.cast_mul,e2 ht,zero_mul,sub_zero,cb]
  obtain ⟨z,hz,det⟩ := scale lay (.inl pm) (2^u) (by positivity) (e2 hu) C₀ D₀ co cp dp
  have one : Han.g ρ 0 = 1 := by
    simpa [Han.g,Han.prodTo] using h.1
  have eq : (mat n fun i j => Han.g ρ (i+j+2)-Han.g ρ (i+1)*Han.g ρ (j+1)) =
      (2^t : ℤ) • mat n (fun i j => C₀ i j + 2^u * D₀ i j) := by
    ext i j
    simp only [mat,of_apply,Matrix.smul_apply,smul_eq_mul,C₀,D₀]
    rw [cg _ (by omega), cg _ (by omega), cg _ (by omega)]
    ring
  change Han.ExactOrder 2 (t*n+u*min (dist m (n+1)) (dist m n))
    (mat (n+1) (fun i j => Han.g ρ (i+j))).det
  rw [consecutive hm,schur _ one,eq]
  exact extract hz det _

end
end Dyadic
end

#print axioms Dyadic.conjecture21
#print axioms Han.conjecture23
#print axioms Dyadic.conjecture25
