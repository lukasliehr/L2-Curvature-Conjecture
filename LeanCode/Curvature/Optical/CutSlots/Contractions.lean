import Curvature.Optical.CutSlots.Contractions.Trace
import Curvature.Tensor.WeightedContractions.Slots
import Curvature.Optical.Negative.Forms
import Curvature.Geometry.RiemannianGauss

/-!
# Independence of the cut frame

For `st:a16-null-curvature:cap` contract the first two slots of the
covariant derivative for the divergence and pair the derivative of
the one-form with ε for the curl. In the mixed term, first contract
the two final form slots. These descriptions do not involve a choice
of orthonormal basis or require a special choice of its sign.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel

open Tensor (oneFormEquiv)
open Tensor.WeightedContractions (permute permute_apply)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

local notation "P" => 𝓘(ℝ,Plane)
attribute [local instance] finite

private theorem slot_diagonal (T : Tensor V 0 3) (x y : V) :
    bilinear (Tensor.insert 0 x (permute (Equiv.swap 0 2) T)) y y =
      bilinear (Tensor.insert 0 y T) y x := by
  rw [bilinear_apply,bilinear_apply,value_insert,value_insert]
  simp only [value,← Tensor.covariant_apply,permute_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

variable (C : CutLevel E M) {v : ℝ} {p : C.level v}
    {e e' : Basis (Fin 2) ℝ (C.tangent p)}

def divSlots (H : C.CovField v 2) (p : C.level v) (x : C.tangent p) :
    Tensor (C.tangent p) 0 2 :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  Tensor.insert 0 x (permute (Equiv.swap 0 2)
    (Tensor.covariantDerivative basis (C.riemannian v).toSmoothMetric H p))

def curlSlots (f : C.CovField v 1) (p : C.level v) : Tensor (C.tangent p) 0 2 :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  Tensor.covariantDerivative basis (C.riemannian v).toSmoothMetric f p

def mixedSlots (H G : C.CovField v 2) (p : C.level v) : Tensor (C.tangent p) 0 2 :=
  Tensor.ofBilinear (LinearMap.comp (bilinear (G p)).flip
    ((C.cutFlat p).symm.toLinearMap.comp (bilinear (H p))))

theorem divSlots_diag (H : C.CovField v 2) (x y : C.tangent p) :
    bilinear (C.divSlots H p x) y y = bilinear (C.covariant H p y) y x := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  rw [divSlots,slot_diagonal,Tensor.covariantDerivative_insert]
  rfl

theorem curlSlots_apply (f : C.CovField v 1) (x y : C.tangent p) :
    bilinear (C.curlSlots f p) x y = oneFormEquiv _ (C.covariant f p x) y := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  rw [← value_one _ (fun _ => y),covariant,← Tensor.covariantDerivative_insert,value_insert,
    bilinear_apply,curlSlots]
  exact congrArg (value _) (by funext i; fin_cases i <;> rfl)

theorem mixedSlots_apply (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (H G : C.CovField v 2) (x y : C.tangent p) :
    bilinear (C.mixedSlots H G p) x y =
      ∑ i, bilinear (H p) x (e i) * bilinear (G p) y (e i) := by
  rw [mixedSlots,bilinear_ofBilinear]
  change bilinear (G p) y ((C.cutFlat p).symm (bilinear (H p) x)) = _
  rw [← e.sum_repr ((C.cutFlat p).symm _),map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,C.dual_coords he,smul_eq_mul]

theorem div_intrinsic (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (H : C.CovField v 2) (x : C.tangent p) :
    C.div H p e x = Tensor.metricPair (C.cutFlat p) 0 2 (C.divSlots H p x)
      (Tensor.ofBilinear (C.cutFlat p).toLinearMap) := by
  simp only [div,C.trace_slots he,C.divSlots_diag]

theorem div_eq (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (he' : Observer.OrthoFrame (C.γ v p).toBilinForm e') (H : C.CovField v 2)
    (x : C.tangent p) : C.div H p e x = C.div H p e' x :=
  (C.div_intrinsic he H x).trans (C.div_intrinsic he' H x).symm

/-- On the two-dimensional cut the scalar curvature is twice the
single sectional curvature in either orthonormal basis. -/
theorem K_eq (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (he' : Observer.OrthoFrame (C.γ v p).toBilinForm e') : C.K p e = C.K p e' := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  have h := (C.riemannian v).scalar_two e he
  have h' := (C.riemannian v).scalar_two e' he'
  exact mul_left_cancel₀ two_ne_zero (h.symm.trans h')

namespace Lift

variable {C} {s : Screen V} (L : C.Lift p s)

theorem curl_intrinsic (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (o : Orientation ℝ V Slot) (f : C.CovField v 1) :
    L.curl o f e = Tensor.metricPair (C.cutFlat p) 0 2
      (Tensor.ofBilinear (L.ε o)) (C.curlSlots f p) := by
  simp only [curl,C.pair_slots he,bilinear_ofBilinear,C.curlSlots_apply]

theorem curl_eq (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (he' : Observer.OrthoFrame (C.γ v p).toBilinForm e') (o : Orientation ℝ V Slot)
    (f : C.CovField v 1) : L.curl o f e = L.curl o f e' :=
  (L.curl_intrinsic he o f).trans (L.curl_intrinsic he' o f).symm

theorem epsilon_sum_intrinsic (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (o : Orientation ℝ V Slot) (H G : C.CovField v 2) :
    (∑ i, ∑ j, ∑ k, L.ε o (e i) (e j) * bilinear (H p) (e i) (e k) *
      bilinear (G p) (e j) (e k)) =
    Tensor.metricPair (C.cutFlat p) 0 2 (Tensor.ofBilinear (L.ε o)) (C.mixedSlots H G p) := by
  simp only [C.pair_slots he,bilinear_ofBilinear,C.mixedSlots_apply he,Finset.mul_sum,mul_assoc]

theorem epsilon_sum_eq (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (he' : Observer.OrthoFrame (C.γ v p).toBilinForm e') (o : Orientation ℝ V Slot)
    (H G : C.CovField v 2) :
    (∑ i, ∑ j, ∑ k, L.ε o (e i) (e j) * bilinear (H p) (e i) (e k) *
      bilinear (G p) (e j) (e k)) =
    ∑ i, ∑ j, ∑ k, L.ε o (e' i) (e' j) * bilinear (H p) (e' i) (e' k) *
      bilinear (G p) (e' j) (e' k) :=
  (L.epsilon_sum_intrinsic he o H G).trans (L.epsilon_sum_intrinsic he' o H G).symm

end Lift
end Curvature.Optical.CutLevel
