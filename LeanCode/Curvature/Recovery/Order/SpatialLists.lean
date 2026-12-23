import Curvature.Recovery.Order.ProductLists
import Curvature.Recovery.Order.SpatialIdentity

/-!
# The spatial source as a fixed list of products

The last assertion of `st:a25-spatial-recovery:identity`. The right side of the equation for `ΔE_0`
is an explicit polynomial in the values of `𝐑`, `A`, `dA`, `dB` and `d²B` at one point. It belongs
to the sum of the product classes `𝐑 dB + dA dB + A d²B + A² dB + A dA`, so it is the image of the
array of these products under one linear map, which is chosen before the slab.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.SpatialSource

open WeylArray (epsilon)

/-- The values at one point of the arrays `A`, `𝐑`, `dA`, `dB` and `d²B`. -/
structure Values where
  A : Fin 3 × Fin 4 × Fin 4 → ℝ
  R : (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ
  dA : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  dB : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  ddB : (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ

/-- The products `𝐑 dB`, `dA dB`, `A d²B`, `A² dB` and `A dA`. -/
def sourceProducts := joined (tensorField Values.R Values.dB)
  (joined (tensorField Values.dA Values.dB) (joined (tensorField Values.A Values.ddB)
    (joined (tensorField (tensorField Values.A Values.A) Values.dB)
      (tensorField Values.A Values.dA))))

namespace Values

/-- The rotation entries. -/
def r (i h j : Fin 3) (v : Values) : ℝ := v.A (i,h.succ,j.succ)
/-- The second fundamental form. -/
def k (i j : Fin 3) (v : Values) : ℝ := -v.A (i,0,j.succ)
/-- The bracket coefficients. -/
def c (j i h : Fin 3) : Values → ℝ := r j h i - r i h j
/-- The trace of the rotation entries. -/
def β (h : Fin 3) : Values → ℝ := ∑ j, r j h j
/-- The derivatives of the rotation entries. -/
def dr (l i h j : Fin 3) (v : Values) : ℝ := v.dA (l,i,h.succ,j.succ)
/-- The derivatives of the second fundamental form. -/
def dk (l i j : Fin 3) (v : Values) : ℝ := -v.dA (l,i,0,j.succ)
/-- The derivatives of the trace. -/
def dβ (l h : Fin 3) : Values → ℝ := ∑ j, dr l j h j

/-- The derivative along `e_i` of the boost entry with index `b` of `𝒟`. -/
def dboost (i b : Fin 3) : Values → ℝ := -(∑ j, (dβ i j * k j b + β j * dk i j b)) -
  ∑ j, ∑ h, (dr i j h b * k j h + r j h b * dk i j h)

/-- The derivative `e_i 𝒟` by the product rule. -/
def dtrace (i : Fin 3) : Fin 4 → Fin 4 → Values → ℝ :=
  Fin.cases (Fin.cases 0 fun b => dboost i b) fun a =>
    Fin.cases (dboost i a) fun b => ∑ j, (dβ i j * r j a b + β j * dr i j a b)

/-- The coefficient `Q_p^h`. -/
def first (p h : Fin 3) : Values → ℝ := ∑ j, dr j j h p -
  ∑ j : Fin 3, (fun v => v.R ((j.succ,p.succ),h.succ,j.succ)) - ∑ j, ∑ u, c j p u * r u h j +
    ∑ j : Fin 3, ∑ κ : Fin 4, ((fun v => v.A (j,h.succ,κ)) * (fun v => v.A (p,κ,j.succ)) -
      (fun v => v.A (p,h.succ,κ)) * fun v => v.A (j,κ,j.succ)) + ∑ j, β j * c p j h

/-- The commutator `U_p B`. -/
def commutator (p : Fin 3) (b : Fin 3 × Fin 4 × Fin 4) : Values → ℝ :=
  ∑ l, ∑ h, c l p h * ((fun v => v.ddB (![l,h],b)) + fun v => v.ddB (![h,l],b)) +
    ∑ h, first p h * fun v => v.dB (h,b)

/-- The right side of the equation for `ΔE_0`. -/
def source (a : Fin 3 × Fin 4 × Fin 4) : Values → ℝ := dtrace a.1 a.2.1 a.2.2 +
  ∑ m, ∑ h, c m a.1 h * (fun v => v.dA (h,m,a.2)) - ∑ m, β m * (fun v => v.dA (m,a)) -
    ∑ p, ∑ l, epsilon a.1 p l • commutator p (l,a.2)

/-! ### Membership in the classes -/

local notation "𝐀" => coordinates Values.A
local notation "𝐑" => coordinates Values.R
local notation "d𝐀" => coordinates Values.dA
local notation "d𝐁" => coordinates Values.dB
local notation "dd𝐁" => coordinates Values.ddB

theorem r_mem (i h j : Fin 3) : r i h j ∈ 𝐀 := entry_mem Values.A _
theorem k_mem (i j : Fin 3) : k i j ∈ 𝐀 := Submodule.neg_mem _ (entry_mem Values.A _)
theorem c_mem (j i h : Fin 3) : c j i h ∈ 𝐀 := Submodule.sub_mem _ (r_mem _ _ _) (r_mem _ _ _)
theorem β_mem (h : Fin 3) : β h ∈ 𝐀 := Submodule.sum_mem _ fun j _ => r_mem j h j
theorem dr_mem (l i h j : Fin 3) : dr l i h j ∈ d𝐀 := entry_mem Values.dA _
theorem dk_mem (l i j : Fin 3) : dk l i j ∈ d𝐀 := Submodule.neg_mem _ (entry_mem Values.dA _)
theorem dβ_mem (l h : Fin 3) : dβ l h ∈ d𝐀 := Submodule.sum_mem _ fun j _ => dr_mem l j h j

/-- Products of the connection and its derivatives in either order. -/
theorem mul_mem' {f f' : Values → ℝ} (h : f ∈ d𝐀) (h' : f' ∈ 𝐀) : f * f' ∈ 𝐀 * d𝐀 := by
  rw [mul_comm f]
  exact Submodule.mul_mem_mul h' h

theorem dboost_mem (i b : Fin 3) : dboost i b ∈ 𝐀 * d𝐀 :=
  Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
    Submodule.add_mem _ (mul_mem' (dβ_mem i j) (k_mem j b))
      (Submodule.mul_mem_mul (β_mem j) (dk_mem i j b))))
    (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun h _ =>
      Submodule.add_mem _ (mul_mem' (dr_mem i j h b) (k_mem j h))
        (Submodule.mul_mem_mul (r_mem j h b) (dk_mem i j h)))

theorem dtrace_mem (i : Fin 3) (α β' : Fin 4) : dtrace i α β' ∈ 𝐀 * d𝐀 := by
  cases α using Fin.cases with
  | zero =>
    cases β' using Fin.cases with
    | zero => exact Submodule.zero_mem _
    | succ b => exact dboost_mem i b
  | succ a =>
    cases β' using Fin.cases with
    | zero => exact dboost_mem i a
    | succ b =>
      change ∑ j, (dβ i j * r j a b + β j * dr i j a b) ∈ _
      exact Submodule.sum_mem _ fun j _ => Submodule.add_mem _ (mul_mem' (dβ_mem i j) (r_mem j a b))
        (Submodule.mul_mem_mul (β_mem j) (dr_mem i j a b))

theorem first_mem (p h : Fin 3) : first p h ∈ 𝐑 ⊔ d𝐀 ⊔ 𝐀 * 𝐀 := by
  have hR {f : Values → ℝ} (hf : f ∈ 𝐑) : f ∈ 𝐑 ⊔ d𝐀 ⊔ 𝐀 * 𝐀 :=
    Submodule.mem_sup_left (Submodule.mem_sup_left hf)
  have hd {f : Values → ℝ} (hf : f ∈ d𝐀) : f ∈ 𝐑 ⊔ d𝐀 ⊔ 𝐀 * 𝐀 :=
    Submodule.mem_sup_left (Submodule.mem_sup_right hf)
  have hA {f : Values → ℝ} (hf : f ∈ 𝐀 * 𝐀) : f ∈ 𝐑 ⊔ d𝐀 ⊔ 𝐀 * 𝐀 := Submodule.mem_sup_right hf
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.sum_mem _ fun j _ => hd (dr_mem j j h p))
    (Submodule.sum_mem _ fun j _ => hR (entry_mem Values.R _)))
    (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun u _ =>
      hA (Submodule.mul_mem_mul (c_mem j p u) (r_mem u h j))))
    (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun κ _ => hA (Submodule.sub_mem _
      (Submodule.mul_mem_mul (entry_mem Values.A _) (entry_mem Values.A _))
      (Submodule.mul_mem_mul (entry_mem Values.A _) (entry_mem Values.A _)))))
    (Submodule.sum_mem _ fun j _ => hA (Submodule.mul_mem_mul (β_mem j) (c_mem p j h)))

theorem commutator_mem (p : Fin 3) (b : Fin 3 × Fin 4 × Fin 4) :
    commutator p b ∈ 𝐀 * dd𝐁 ⊔ (𝐑 ⊔ d𝐀 ⊔ 𝐀 * 𝐀) * d𝐁 :=
  Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sum_mem _ fun l _ =>
    Submodule.sum_mem _ fun h _ => Submodule.mul_mem_mul (c_mem l p h)
      (Submodule.add_mem _ (entry_mem Values.ddB _) (entry_mem Values.ddB _))))
    (Submodule.mem_sup_right (Submodule.sum_mem _ fun h _ =>
      Submodule.mul_mem_mul (first_mem p h) (entry_mem Values.dB _)))

/-- The class of the source. -/
theorem source_mem (a : Fin 3 × Fin 4 × Fin 4) :
    source a ∈ 𝐑 * d𝐁 ⊔ (d𝐀 * d𝐁 ⊔ (𝐀 * dd𝐁 ⊔ (𝐀 * 𝐀 * d𝐁 ⊔ 𝐀 * d𝐀))) := by
  have hA {f : Values → ℝ} (hf : f ∈ 𝐀 * d𝐀) :
      f ∈ 𝐑 * d𝐁 ⊔ (d𝐀 * d𝐁 ⊔ (𝐀 * dd𝐁 ⊔ (𝐀 * 𝐀 * d𝐁 ⊔ 𝐀 * d𝐀))) :=
    Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_sup_right
      (Submodule.mem_sup_right hf)))
  have hU : 𝐀 * dd𝐁 ⊔ (𝐑 ⊔ d𝐀 ⊔ 𝐀 * 𝐀) * d𝐁 ≤
      𝐑 * d𝐁 ⊔ (d𝐀 * d𝐁 ⊔ (𝐀 * dd𝐁 ⊔ (𝐀 * 𝐀 * d𝐁 ⊔ 𝐀 * d𝐀))) := by
    rw [Submodule.sup_mul,Submodule.sup_mul]
    refine sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (sup_le le_sup_left
      (le_sup_of_le_right le_sup_left)) (le_sup_of_le_right (le_sup_of_le_right
        (le_sup_of_le_right le_sup_left))))
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (hA (dtrace_mem _ _ _))
    (Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun h _ => hA
      (Submodule.mul_mem_mul (c_mem m a.1 h) (entry_mem Values.dA _))))
    (Submodule.sum_mem _ fun m _ => hA (Submodule.mul_mem_mul (β_mem m) (entry_mem Values.dA _))))
    (Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (hU (commutator_mem p (l,a.2))))

/-- The source is a fixed linear image of the array of products. -/
theorem exists_source : ∃ Φ : (_ → ℝ) →ₗ[ℝ] Fin 3 × Fin 4 × Fin 4 → ℝ, ∀ v : Values,
    (fun a => source a v) = Φ (sourceProducts v) := by
  refine exists_linear (U := sourceProducts) (W := fun v a => source a v) fun a => ?_
  have hm {S S' : Submodule ℝ (Values → ℝ)} {κ κ' : Type} {U : Values → κ → ℝ}
      {V : Values → κ' → ℝ} (h : S ≤ coordinates U) (h' : S' ≤ coordinates V) :
      S ⊔ S' ≤ coordinates (joined U V) := (sup_le_sup h h').trans (coordinates_sup U V)
  exact hm (coordinates_mul _ _) (hm (coordinates_mul _ _) (hm (coordinates_mul _ _)
    (hm ((mul_le_mul' (coordinates_mul _ _) le_rfl).trans (coordinates_mul _ _))
      (coordinates_mul _ _)))) (source_mem a)

end Values

end Curvature.Recovery.SpatialSource
