import Curvature.Recovery.CurvatureEvolution
import Curvature.Recovery.Order.EllipticSource

/-!
# The product lists after one time derivative

For `st:a25-temporal-remainder:source`. The five classes of the spatial source are products of
point values. The product rule, the time bracket `T d_iX = d_iTX + a_iTX + R_i^h d_hX` and the
evolution of the curvature write their time derivatives as polynomials in the point values. Each
polynomial is one fixed linear map of the list of products in the corresponding row of the table.
-/

open Set
noncomputable section

namespace Curvature.Recovery.TimeSource

open Elliptic.Values (left_le right_le)

/-- The values at a point in the table. The first slot of `full` is the time slot. -/
structure Values where
  /-- the spatial connection -/
  A : Fin 3 × Fin 4 × Fin 4 → ℝ
  /-- the full connection -/
  full : Fin 4 × Fin 4 × Fin 4 → ℝ
  /-- the acceleration -/
  a : Fin 3 → ℝ
  /-- the curvature -/
  R : (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ
  TA : Fin 3 × Fin 4 × Fin 4 → ℝ
  TB : Fin 3 × Fin 4 × Fin 4 → ℝ
  dR : Fin 3 × (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ
  dA : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  dfull : Fin 3 × Fin 4 × Fin 4 × Fin 4 → ℝ
  da : Fin 3 × Fin 3 → ℝ
  dTA : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  dB : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  dTB : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  ddB : (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ
  ddTB : (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ

namespace Values

/-! ### The rows of the table -/

/-- `(d𝐑)dB, 𝐑 dTB, 𝒜 𝐑 dB, a 𝐑 TB` -/
def rowOne := joined (tensorField dR dB) (joined (tensorField R dTB)
  (joined (tensorField full (tensorField R dB)) (tensorField a (tensorField R TB))))
/-- `dTA dB, dA dTB, a TA dB, 𝒜 dA dB, a dA TB` -/
def rowTwo := joined (tensorField dTA dB) (joined (tensorField dA dTB)
  (joined (tensorField a (tensorField TA dB)) (joined (tensorField full (tensorField dA dB))
    (tensorField a (tensorField dA TB)))))
/-- `TA d²B, A d²TB, A da TB, A a dTB, A d𝒜 dB, A 𝒜 d²B, A a²TB, A a 𝒜 dB` -/
def rowThree := joined (tensorField TA ddB) (joined (tensorField A ddTB)
  (joined (tensorField A (tensorField da TB)) (joined (tensorField A (tensorField a dTB))
    (joined (tensorField A (tensorField dfull dB)) (joined (tensorField A (tensorField full ddB))
      (joined (tensorField A (tensorField a (tensorField a TB)))
        (tensorField A (tensorField a (tensorField full dB)))))))))
/-- `A TA dB, A²dTB, A²a TB, A²𝒜 dB` -/
def rowFour := joined (tensorField A (tensorField TA dB))
  (joined (tensorField (tensorField A A) dTB)
    (joined (tensorField (tensorField A A) (tensorField a TB))
      (tensorField (tensorField A A) (tensorField full dB))))
/-- `TA dA, A dTA, A a TA, A 𝒜 dA` -/
def rowFive := joined (tensorField TA dA) (joined (tensorField A dTA)
  (joined (tensorField A (tensorField a TA)) (tensorField A (tensorField full dA))))

/-! ### The time derivatives of the factors -/

/-- `R_i^h = k_ih + q^h_i` -/
def bracket (i h : Fin 3) : Values → ℝ :=
  -(fun v => v.full (i.succ,h.succ,0)) + fun v => v.full (0,h.succ,i.succ)
/-- `d_l R_i^h` -/
def dbracket (l i h : Fin 3) : Values → ℝ :=
  -(fun v => v.dfull (l,i.succ,h.succ,0)) + fun v => v.dfull (l,0,h.succ,i.succ)
/-- `T d_iA` -/
def timeA (b : Fin 3 × Fin 3 × Fin 4 × Fin 4) : Values → ℝ := (fun v => v.dTA b) +
  (fun v => v.a b.1) * (fun v => v.TA b.2) + ∑ h, bracket b.1 h * fun v => v.dA (h,b.2)
/-- `T d_iB` -/
def timeB (b : Fin 3 × Fin 3 × Fin 4 × Fin 4) : Values → ℝ := (fun v => v.dTB b) +
  (fun v => v.a b.1) * (fun v => v.TB b.2) + ∑ h, bracket b.1 h * fun v => v.dB (h,b.2)
/-- `T 𝐑` -/
def timeR (b : (Fin 4 × Fin 4) × Fin 4 × Fin 4) : Values → ℝ := fun v =>
  (∑ k, principal k (fun c => v.dR (k,c)) + quadratic v.full v.R) b
/-- `T d_pd_qB` -/
def timeSecond (p q : Fin 3) (b : Fin 3 × Fin 4 × Fin 4) : Values → ℝ :=
  (fun v => v.ddTB (![p,q],b)) + (fun v => v.da (p,q)) * (fun v => v.TB b) +
    (fun v => v.a q) * (fun v => v.dTB (p,b)) + ∑ h, dbracket p q h * (fun v => v.dB (h,b)) +
    ∑ h, bracket q h * (fun v => v.ddB (![p,h],b)) + (fun v => v.a p) * timeB (q,b) +
    ∑ h, bracket p h * fun v => v.ddB (![h,q],b)

/-! ### Membership in the lists -/

local notation "𝐀" => coordinates Values.A
local notation "𝐅" => coordinates Values.full
local notation "𝐚" => coordinates Values.a
local notation "𝐑" => coordinates Values.R
local notation "T𝐀" => coordinates Values.TA
local notation "T𝐁" => coordinates Values.TB
local notation "d𝐑" => coordinates Values.dR
local notation "d𝐀" => coordinates Values.dA
local notation "d𝐅" => coordinates Values.dfull
local notation "d𝐚" => coordinates Values.da
local notation "dT𝐀" => coordinates Values.dTA
local notation "d𝐁" => coordinates Values.dB
local notation "dT𝐁" => coordinates Values.dTB
local notation "dd𝐁" => coordinates Values.ddB
local notation "ddT𝐁" => coordinates Values.ddTB

section Lattice

variable {T κ κ' : Type*} {U : T → κ → ℝ} {V : T → κ' → ℝ} {S S' : Submodule ℝ (T → ℝ)}

theorem in_left (h : S ≤ coordinates U) : S ≤ coordinates (joined U V) := h.trans (left_le U V)
theorem in_right (h : S ≤ coordinates V) : S ≤ coordinates (joined U V) := h.trans (right_le U V)
theorem in_tensor (h : S ≤ coordinates U) (h' : S' ≤ coordinates V) :
    S * S' ≤ coordinates (tensorField U V) := (mul_le_mul' h h').trans (coordinates_mul U V)

end Lattice

theorem bracket_mem (i h : Fin 3) : bracket i h ∈ 𝐅 :=
  add_mem (neg_mem (entry_mem full _)) (entry_mem full _)

theorem dbracket_mem (l i h : Fin 3) : dbracket l i h ∈ d𝐅 :=
  add_mem (neg_mem (entry_mem dfull _)) (entry_mem dfull _)

/-- A bilinear map in coordinates. -/
theorem bilinear_mem {T κ κ' o : Type*} [Fintype κ] [Fintype κ'] {U : T → κ → ℝ}
    {V : T → κ' → ℝ} (Φ : (κ → ℝ) →ₗ[ℝ] (κ' → ℝ) →ₗ[ℝ] o → ℝ) (b : o) :
    (fun z => Φ (U z) (V z) b) ∈ coordinates U * coordinates V := by
  classical
  have he : (fun z => Φ (U z) (V z) b) = ∑ i, ∑ j, Φ (Pi.single i 1) (Pi.single j 1) b •
      ((fun z => U z i) * fun z => V z j) := by
    funext z
    rw [LinearMap.pi_apply_eq_sum_univ Φ (U z),LinearMap.sum_apply,Finset.sum_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply,LinearMap.pi_apply_eq_sum_univ _ (V z),Pi.smul_apply,
      Finset.sum_apply,Finset.sum_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₁ : (fun k => if i = k then (1:ℝ) else 0) = Pi.single i 1 :=
      funext fun k => by simp [Pi.single_apply,eq_comm]
    have h₂ : (fun k => if j = k then (1:ℝ) else 0) = Pi.single j 1 :=
      funext fun k => by simp [Pi.single_apply,eq_comm]
    simp only [h₁,h₂,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    ring
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.mul_mem_mul (entry_mem U i) (entry_mem V j))

theorem timeR_mem (b : (Fin 4 × Fin 4) × Fin 4 × Fin 4) : timeR b ∈ d𝐑 ⊔ 𝐅 * 𝐑 := by
  have he : timeR b = (∑ k, fun v : Values => principal k (fun c => v.dR (k,c)) b) +
      fun v => quadratic v.full v.R b := by
    funext v
    simp only [timeR,Pi.add_apply,Finset.sum_apply]
  rw [he]
  refine add_mem (Submodule.mem_sup_left (Submodule.sum_mem _ fun k _ => ?_))
    (Submodule.mem_sup_right (bilinear_mem (U := full) (V := R) quadratic b))
  exact Elliptic.Values.linear_mem (U := fun (v : Values) c => v.dR (k,c))
    (coordinates_le fun c => entry_mem dR (k,c)) (principal k) b

theorem timeA_mem (b : Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    timeA b ∈ dT𝐀 ⊔ (𝐚 * T𝐀 ⊔ 𝐅 * d𝐀) := by
  refine add_mem (add_mem (Submodule.mem_sup_left (entry_mem dTA b)) ?_) ?_
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left
      (Submodule.mul_mem_mul (entry_mem a _) (entry_mem TA _)))
  · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.sum_mem _ fun h _ =>
      Submodule.mul_mem_mul (bracket_mem _ h) (entry_mem dA _)))

theorem timeB_mem (b : Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    timeB b ∈ dT𝐁 ⊔ (𝐚 * T𝐁 ⊔ 𝐅 * d𝐁) := by
  refine add_mem (add_mem (Submodule.mem_sup_left (entry_mem dTB b)) ?_) ?_
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left
      (Submodule.mul_mem_mul (entry_mem a _) (entry_mem TB _)))
  · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.sum_mem _ fun h _ =>
      Submodule.mul_mem_mul (bracket_mem _ h) (entry_mem dB _)))

theorem timeSecond_mem (p q : Fin 3) (b : Fin 3 × Fin 4 × Fin 4) : timeSecond p q b ∈
    ddT𝐁 ⊔ (d𝐚 * T𝐁 ⊔ (𝐚 * dT𝐁 ⊔ (d𝐅 * d𝐁 ⊔ (𝐅 * dd𝐁 ⊔ (𝐚 * (𝐚 * T𝐁) ⊔ 𝐚 * (𝐅 * d𝐁)))))) := by
  let S₆ := 𝐚 * (𝐚 * T𝐁) ⊔ 𝐚 * (𝐅 * d𝐁)
  let S₅ := 𝐅 * dd𝐁 ⊔ S₆
  let S₄ := d𝐅 * d𝐁 ⊔ S₅
  let S₃ := 𝐚 * dT𝐁 ⊔ S₄
  let S₂ := d𝐚 * T𝐁 ⊔ S₃
  have h₄ : S₄ ≤ ddT𝐁 ⊔ S₂ := (le_sup_right.trans le_sup_right).trans le_sup_right
  have h₅ : S₅ ≤ ddT𝐁 ⊔ S₂ := le_sup_right.trans h₄
  have h₆ : S₆ ≤ ddT𝐁 ⊔ S₂ := le_sup_right.trans h₅
  have hF (i : Fin 3) (w : Fin 3 → Fin 2 → Fin 3) :
      ∑ h, bracket i h * (fun v => v.ddB (w h,b)) ∈ ddT𝐁 ⊔ S₂ :=
    h₅ (Submodule.mem_sup_left (Submodule.sum_mem _ fun h _ =>
      Submodule.mul_mem_mul (bracket_mem i h) (entry_mem ddB _)))
  have h₃ {f : Values → ℝ} (h : f ∈ 𝐚 * dT𝐁) : f ∈ ddT𝐁 ⊔ S₂ :=
    Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_sup_left h))
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (Submodule.mem_sup_left (entry_mem ddTB _)) ?_) ?_) ?_) (hF q _)) ?_) (hF p _)
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left
      (Submodule.mul_mem_mul (entry_mem da _) (entry_mem TB _)))
  · exact h₃ (Submodule.mul_mem_mul (entry_mem a _) (entry_mem dTB _))
  · exact h₄ (Submodule.mem_sup_left (Submodule.sum_mem _ fun h _ =>
      Submodule.mul_mem_mul (dbracket_mem _ _ h) (entry_mem dB _)))
  · have h := Submodule.mul_mem_mul (entry_mem a p) (timeB_mem (q,b))
    rw [Submodule.mul_sup,Submodule.mul_sup] at h
    exact (sup_le (fun f hf => h₃ hf) (sup_le (le_sup_left.trans h₆)
      (le_sup_right.trans h₆)) : _ ≤ ddT𝐁 ⊔ S₂) h

/-! ### The classes after one time derivative -/

/-- `T(𝐑 dB)` -/
def timeOne (b : ((Fin 4 × Fin 4) × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    Values → ℝ := timeR b.1 * (fun v => v.dB b.2) + (fun v => v.R b.1) * timeB b.2
/-- `T(dA dB)` -/
def timeTwo (b : (Fin 3 × Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    Values → ℝ := timeA b.1 * (fun v => v.dB b.2) + (fun v => v.dA b.1) * timeB b.2
/-- `T(A d²B)` -/
def timeThree (b : (Fin 3 × Fin 4 × Fin 4) × (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4) :
    Values → ℝ := (fun v => v.TA b.1) * (fun v => v.ddB b.2) +
      (fun v => v.A b.1) * timeSecond (b.2.1 0) (b.2.1 1) b.2.2
/-- `T(A²dB)` -/
def timeFour (b : ((Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 4 × Fin 4) ×
    Fin 3 × Fin 3 × Fin 4 × Fin 4) : Values → ℝ :=
  (fun v => v.A b.1.2) * ((fun v => v.TA b.1.1) * fun v => v.dB b.2) +
    (fun v => v.A b.1.1) * ((fun v => v.TA b.1.2) * fun v => v.dB b.2) +
      ((fun v => v.A b.1.1) * fun v => v.A b.1.2) * timeB b.2
/-- `T(A dA)` -/
def timeFive (b : (Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 4 × Fin 4) : Values → ℝ :=
  (fun v => v.TA b.1) * (fun v => v.dA b.2) + (fun v => v.A b.1) * timeA b.2

theorem timeOne_mem (b : ((Fin 4 × Fin 4) × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    timeOne b ∈ coordinates rowOne := by
  have h₁ := Submodule.mul_mem_mul (timeR_mem b.1) (entry_mem dB b.2)
  have h₂ := Submodule.mul_mem_mul (entry_mem R b.1) (timeB_mem b.2)
  rw [Submodule.sup_mul,mul_assoc] at h₁
  rw [Submodule.mul_sup,Submodule.mul_sup,mul_left_comm 𝐑 𝐚,mul_left_comm 𝐑 𝐅] at h₂
  have hF : 𝐅 * (𝐑 * d𝐁) ≤ coordinates rowOne :=
    in_right (in_right (in_left (in_tensor le_rfl (in_tensor le_rfl le_rfl))))
  exact add_mem ((sup_le (in_left (in_tensor le_rfl le_rfl)) hF : _ ≤ coordinates rowOne) h₁)
    ((sup_le (in_right (in_left (in_tensor le_rfl le_rfl))) (sup_le (in_right (in_right (in_right
      (in_tensor le_rfl (in_tensor le_rfl le_rfl))))) hF) : _ ≤ coordinates rowOne) h₂)

theorem timeTwo_mem (b : (Fin 3 × Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    timeTwo b ∈ coordinates rowTwo := by
  have h₁ := Submodule.mul_mem_mul (timeA_mem b.1) (entry_mem dB b.2)
  have h₂ := Submodule.mul_mem_mul (entry_mem dA b.1) (timeB_mem b.2)
  rw [Submodule.sup_mul,Submodule.sup_mul,mul_assoc,mul_assoc] at h₁
  rw [Submodule.mul_sup,Submodule.mul_sup,mul_left_comm d𝐀 𝐚,mul_left_comm d𝐀 𝐅] at h₂
  have hF : 𝐅 * (d𝐀 * d𝐁) ≤ coordinates rowTwo :=
    in_right (in_right (in_right (in_left (in_tensor le_rfl (in_tensor le_rfl le_rfl)))))
  exact add_mem ((sup_le (in_left (in_tensor le_rfl le_rfl)) (sup_le (in_right (in_right
    (in_left (in_tensor le_rfl (in_tensor le_rfl le_rfl))))) hF) : _ ≤ coordinates rowTwo) h₁)
    ((sup_le (in_right (in_left (in_tensor le_rfl le_rfl))) (sup_le (in_right (in_right (in_right
      (in_right (in_tensor le_rfl (in_tensor le_rfl le_rfl)))))) hF) : _ ≤ coordinates rowTwo) h₂)

theorem timeThree_mem (b : (Fin 3 × Fin 4 × Fin 4) × (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4) :
    timeThree b ∈ coordinates rowThree := by
  have h₁ := Submodule.mul_mem_mul (entry_mem TA b.1) (entry_mem ddB b.2)
  have h₂ := Submodule.mul_mem_mul (entry_mem A b.1) (timeSecond_mem (b.2.1 0) (b.2.1 1) b.2.2)
  simp only [Submodule.mul_sup] at h₂
  have h₃ {S S' S'' : Submodule ℝ (Values → ℝ)} {κ₁ κ₂ κ₃ : Type} {U : Values → κ₁ → ℝ}
      {V : Values → κ₂ → ℝ} {W : Values → κ₃ → ℝ} (hU : S ≤ coordinates U)
      (hV : S' ≤ coordinates V) (hW : S'' ≤ coordinates W) :
      S * (S' * S'') ≤ coordinates (tensorField U (tensorField V W)) :=
    in_tensor hU (in_tensor hV hW)
  refine add_mem (in_left (in_tensor le_rfl le_rfl) h₁) (?_ : _ ∈ coordinates rowThree)
  refine (in_right ?_ : _ ≤ coordinates rowThree) h₂
  refine sup_le (in_left (in_tensor le_rfl le_rfl)) (in_right ?_)
  refine sup_le (in_left (h₃ le_rfl le_rfl le_rfl)) (in_right ?_)
  refine sup_le (in_left (h₃ le_rfl le_rfl le_rfl)) (in_right ?_)
  refine sup_le (in_left (h₃ le_rfl le_rfl le_rfl)) (in_right ?_)
  refine sup_le (in_left (h₃ le_rfl le_rfl le_rfl)) (in_right ?_)
  exact sup_le (in_left (in_tensor le_rfl (h₃ le_rfl le_rfl le_rfl)))
    (in_right (in_tensor le_rfl (h₃ le_rfl le_rfl le_rfl)))

theorem timeFour_mem (b : ((Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 4 × Fin 4) ×
    Fin 3 × Fin 3 × Fin 4 × Fin 4) : timeFour b ∈ coordinates rowFour := by
  have hA : 𝐀 * (T𝐀 * d𝐁) ≤ coordinates rowFour :=
    in_left (in_tensor le_rfl (in_tensor le_rfl le_rfl))
  have h₁ (c c' : Fin 3 × Fin 4 × Fin 4) := Submodule.mul_mem_mul (entry_mem A c)
    (Submodule.mul_mem_mul (entry_mem TA c') (entry_mem dB b.2))
  have h₂ := Submodule.mul_mem_mul (Submodule.mul_mem_mul (entry_mem A b.1.1) (entry_mem A b.1.2))
    (timeB_mem b.2)
  simp only [Submodule.mul_sup] at h₂
  have hAA : 𝐀 * 𝐀 ≤ coordinates (tensorField A A) := coordinates_mul A A
  refine add_mem (add_mem (hA (h₁ _ _)) (hA (h₁ _ _))) (?_ : _ ∈ coordinates rowFour)
  refine (in_right ?_ : _ ≤ coordinates rowFour) h₂
  exact sup_le (in_left (in_tensor hAA le_rfl)) (in_right
    (sup_le (in_left (in_tensor hAA (in_tensor le_rfl le_rfl)))
      (in_right (in_tensor hAA (in_tensor le_rfl le_rfl)))))

theorem timeFive_mem (b : (Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    timeFive b ∈ coordinates rowFive := by
  have h₁ := Submodule.mul_mem_mul (entry_mem TA b.1) (entry_mem dA b.2)
  have h₂ := Submodule.mul_mem_mul (entry_mem A b.1) (timeA_mem b.2)
  simp only [Submodule.mul_sup] at h₂
  refine add_mem (in_left (in_tensor le_rfl le_rfl) h₁) (?_ : _ ∈ coordinates rowFive)
  refine (in_right ?_ : _ ≤ coordinates rowFive) h₂
  exact sup_le (in_left (in_tensor le_rfl le_rfl)) (in_right
    (sup_le (in_left (in_tensor le_rfl (in_tensor le_rfl le_rfl)))
      (in_right (in_tensor le_rfl (in_tensor le_rfl le_rfl)))))

end Values

end Curvature.Recovery.TimeSource
