import Curvature.Introduction.Development.ObserverTransfer.Cut
import Curvature.Introduction.Development.Observer.Lengths
import Curvature.Geometry.EmbeddedClock

/-!
# Leaf isometries of smooth temporal spacetimes

For `st:fm208-2:observer-transfer`, corestrict the ambient diffeomorphism
and its inverse directly to their corresponding levels. The clock row
of the differential is unchanged by a constant shift. The isometry
therefore preserves the future normal and the ambient curvature jets
in the observer metric even at a cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {g : BilinearField I M} {f : BilinearField I' N} {J K : Time.Domain}
    {t : M → ℝ} {u : N → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : K, ChartedSpace X (Leaf K u s)]

/-- Smooth isometry in the open extension convention through a boundary.
The clock translation is constant on the entire domain. -/
structure ClockIsometry (_h : Space I g J t) (_k : Space I' f K u) (d : ℝ) where
  map : M ≃ₘ^∞⟮I,I'⟯ N
  extensions : HasChartExtensions I I' map
  metric : inducedField I I' map f = g
  clock : ∀ p, u (map p) = t p + d

namespace ClockIsometry

variable {h : Space I g J t} {k : Space I' f K u} {d : ℝ}
    (F : h.ClockIsometry k d) {s : J} {r : K} (hr : r.val = s.val + d)

def leaf : Leaf J t s ≃ₘ^∞⟮S,S⟯ Leaf K u r where
  toFun p := ⟨F.map p.val,by rw [F.clock,p.property,hr]⟩
  invFun q := ⟨F.map.symm q.val,by
    have H := F.clock (F.map.symm q.val)
    rw [F.map.apply_symm_apply,q.property] at H
    exact add_right_cancel (H.symm.trans hr)⟩
  left_inv p := Subtype.ext (F.map.symm_apply_apply p.val)
  right_inv q := Subtype.ext (F.map.apply_symm_apply q.val)
  contMDiff_toFun := k.corestrict (F.map.contMDiff.comp (h.slab.smooth s))
  contMDiff_invFun := h.corestrict (F.map.symm.contMDiff.comp (k.slab.smooth r))

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem leaf_val (p : Leaf J t s) : (F.leaf hr p).val = F.map p.val := rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem clock_d (p : M) : mvfderiv I (u ∘ F.map) p = mvfderiv I t p := by
  have he : u ∘ F.map = shiftedClock t (-d) :=
    funext fun q => (F.clock q).trans (sub_neg_eq_add _ _).symm
  rw [he,h.shiftedClock_d]

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem metric_apply (p : M) (v w : TangentSpace I p) :
    g p v w = f (F.map p) (mfderiv I I' F.map p v) (mfderiv I I' F.map p w) := by
  exact congrArg (fun B : BilinearField I M => B p v w) F.metric.symm

theorem normal_map (hu : SmoothScalar I' u) (p : M) :
    mfderiv I I' F.map p (normal I g t p) = normal I' f u (F.map p) :=
  h.slab.metric.normal_map k.slab.metric.toSmoothMetric (F.map.mdifferentiable (by simp))
    F.extensions (h.slab.dimension.trans k.slab.dimension.symm) F.metric_apply hu F.clock_d p

variable [∀ s : J, IsManifold S ∞ (Leaf J t s)] [∀ s : K, IsManifold S ∞ (Leaf K u s)]

theorem forms (ht : SmoothScalar I t) (hu : SmoothScalar I' u) :
    inducedField S S (F.leaf hr) (inducedField S I' (inclusion K u r) f) =
      inducedField S I (inclusion J t s) g ∧
    inducedField S S (F.leaf hr) (k.spacelike r).k = (h.spacelike s).k := by
  have he (p : Leaf J t s) (v w : TangentSpace S p) :=
    h.slab.metric.embedded_level_transport k.slab.metric.toSmoothMetric
      (F.map.mdifferentiable (by simp)) F.extensions (h.slab.dimension.trans k.slab.dimension.symm)
      F.metric_apply ht hu F.clock_d h.slab.timelike k.slab.timelike
      ((h.slab.smooth s).mdifferentiable (by simp) p) ((F.leaf hr).mdifferentiable (by simp) p)
      ((k.slab.smooth r).mdifferentiable (by simp) (F.leaf hr p)) rfl v w
  constructor
  · funext p
    ext v w
    exact (he p v w).1.symm
  · funext p
    ext v w
    exact (he p v w).2.symm

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] [∀ s : K, IsManifold S ∞ (Leaf K u s)] in
theorem jet_length (hu : SmoothScalar I' u) (j : ℕ) (p : Leaf J t s) :
    h.observerLength s (h.curvatureJet s j) p =
      k.observerLength r (k.curvatureJet r j) (F.leaf hr p) := by
  letI := tangent_finite I p.val
  letI := tangent_finite I' (F.map p.val)
  let b := finBasis ℝ (TangentSpace I p.val)
  let c := finBasis ℝ (TangentSpace I' (F.map p.val))
  obtain ⟨_,hb⟩ := h.slab.metric.frame p.val
  have h₁ : 0 ≤ h.observerLength s (h.curvatureJet s j) p := Real.sqrt_nonneg _
  have h₂ : 0 ≤ k.observerLength r (k.curvatureJet r j) (F.leaf hr p) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ h₁ h₂).mp
  rw [h.observerJet_sq s j p b,k.observerJet_sq r j (F.leaf hr p) c,
    h.slab.metric.observerSq_map k.slab.metric.toSmoothMetric (F.map.mdifferentiable (by simp))
      F.extensions (h.slab.dimension.trans k.slab.dimension.symm) F.metric_apply j
      (h.slab.unit p.val) hb b c,F.normal_map hu]
  rfl

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]

include F hr in
theorem H_eq (ht : SmoothScalar I t) (hu : SmoothScalar I' u) (m : ℕ) :
    h.H s m = k.H r m :=
  h.H_isometry k s r (F.leaf hr) (F.forms hr ht hu).1 (F.jet_length hr hu) m

end ClockIsometry
end Curvature.Temporal.Space
