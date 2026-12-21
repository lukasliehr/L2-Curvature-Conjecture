import Curvature.Atoms.Setting.Tests
import Curvature.Connection.Setting.Slab
import Curvature.Geometry.MaximalSlab
import Curvature.Measure.Coarea.Temporal

/-!
# Framed maximal slabs

Definition 105.2 (`st:bobo6:setting`), part (F). Retain the original
clock and full leaf subtypes. Normal coordinates can be based on any
included leaf. The translated clock is used for the Cauchy test.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms

open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M]

/-- An adapted frame and the additional numerical bounds of part (F).
The leaves, vacuum and completeness belong to the same maximal slab. -/
structure FramedSlab (g : BilinearField A M) (J : Time.Domain) (t : M → ℝ)
    (a b : ℝ) (o : DivCurl.TimeOrientation A g)
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] where
  slab : MaximalSlab g J t a b o
  duration : b - a ≤ 1
  frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace A p)
  orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0
  first : ∀ p, frame p 0 = normal A g t p
  smooth : ∀ i, SmoothField A (fun p => frame p i)
  lapse_bounds : ∀ p, lapse A g t p ∈ Icc (1/2) (3/2)

namespace FramedSlab
variable {g : BilinearField A M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : FramedSlab g J t a b o)

/-- No spatial gauge condition is needed at this point. -/
def setting : Connection.Setting A g t :=
  h.slab.toSetting h.frame h.orthonormal h.first h.smooth

def leafFrame (s : J) (p : Leaf J t s) : Basis (Fin 3) ℝ (TangentSpace S p) :=
  h.setting.leafFrame (h.slab.connection_level s) p

theorem leaf_frame (s : J) (p : Leaf J t s) (i k : Fin 3) :
    mfderiv S A (inclusion J t s) p (h.leafFrame s p i) = h.frame p.val i.succ ∧
    inducedField S A (inclusion J t s) g p (h.leafFrame s p i) (h.leafFrame s p k) =
      if i = k then 1 else 0 := by
  let L := h.slab.connection_level s
  refine ⟨?_, h.setting.leafFrame_orthonormal L p i k⟩
  rw [leafFrame, h.setting.leafFrame_apply]
  exact h.setting.push_leafE L i p

theorem observer_frame (p : M) (i k : Fin 4) :
    h.slab.metric.observerFlat (h.slab.slab.unit p) (h.frame p i) (h.frame p k) =
      if i = k then 1 else 0 := by
  rw [IsLorentzian.observerFlat_apply]
  rw [← h.first p]
  have he (u v) : g p (h.frame p u) (h.frame p v) =
      if u = v then Connection.sign u else 0 := h.setting.gram p u v
  rw [he, he, he]
  fin_cases i <;> fin_cases k <;> norm_num [Connection.sign]

variable [T2Space M]

theorem coordinates (s : J) :
    Temporal.ProductConclusion A g J t s (inclusion J t s) (h.slab.product s) ∧
    (∀ r : J, ∀ x : Leaf J t s, h.slab.product s (r.val,x) = (h.slab.flow s r x).val) ∧
    (∀ r : J, ∀ x : Leaf J t s, t (h.slab.product s (r.val,x)) = r.val) :=
  ⟨h.slab.product_result s, fun _ _ => rfl, fun r x => (h.slab.flow s r x).property⟩

end FramedSlab
end Curvature.Atoms
