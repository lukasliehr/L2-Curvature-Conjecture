import Curvature.LowReference.ExportGeometry.Faces
import Curvature.LowReference.ExportGeometry.Match
import Curvature.LowReference.NormalLabels.Curvature

/-!
# Curvature and flux of the export

For `st:fd180-6:geometry`. The observer metric `h_T = g + 2T♭⊗T♭` is even in T, so all observer
lengths of the export are those of the forward clock. Its generator is `L^q = q(T + σN_σ)`, and the
full faces carry the measures `n dt dA` of the forward product. Hence the curvature norm on the
fibre at `τ` is the one of the framed product at `qτ`, and the flux of `v_σ^q` through every full
face is the one of `u_σ`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.ExportGeometry

/-- The insertion of a vector in a slot is linear in the vector. -/
theorem insert_factor {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {r s : ℕ}
    (j : Fin (s+1)) (a : ℝ) (v : V) (F : Tensor V r (s+1)) :
    Tensor.insert j (a • v) F = a • Tensor.insert j v F := by
  simp only [Tensor.insert,LinearMap.comp_apply,map_smul,TensorProduct.map_smul_left,
    LinearMap.smul_apply]

section Even

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] {g : BilinearField I M} (hg : IsLorentzian I g) {p : M}
    {T T' : TangentSpace I p} (ht : g p T T = -1) (ht' : g p T' T' = -1) {q : ℝ}
    (hq : q * q = 1)

include hq in
/-- The observer metric is even in the unit vector. -/
theorem observer_flat_even (h : T' = q • T) : hg.observerFlat ht' = hg.observerFlat ht := by
  refine LinearEquiv.ext fun u => LinearMap.ext fun v => ?_
  rw [hg.observerFlat_apply,hg.observerFlat_apply,h,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linear_combination 2 * g p u T * g p v T * hq

include hq in
theorem observer_norm_even (h : T' = q • T) {r s : ℕ} (F : Tensor (TangentSpace I p) r s) :
    hg.observerNorm ht' F = hg.observerNorm ht F :=
  congrArg (fun L => Tensor.metricNorm L F) (observer_flat_even hg ht ht' hq h)

include hq in
theorem observer_norm_sign {r s : ℕ} (F : Tensor (TangentSpace I p) r s) :
    hg.observerNorm ht (q • F) = hg.observerNorm ht F := by
  rw [IsLorentzian.observerNorm,IsLorentzian.observerNorm,Tensor.metricNorm,Tensor.metricNorm,
    map_smul,map_smul,LinearMap.smul_apply,smul_smul,hq,one_smul]

include hq in
/-- The length of a contraction is even in the pair of the unit vector and the inserted vector. -/
theorem observer_insert_even (h : T' = q • T) {L L' : TangentSpace I p} (hL : L' = q • L) {s : ℕ}
    (F : Tensor (TangentSpace I p) 0 (s+1)) :
    hg.observerNorm ht' (Tensor.insert 0 L' F) = hg.observerNorm ht (Tensor.insert 0 L F) := by
  letI := tangent_finite I p
  rw [observer_norm_even hg ht ht' hq h,hL,insert_factor,observer_norm_sign hg ht hq]

end Even

end Curvature.LowReference.ExportGeometry

namespace Curvature.LowReference.Selected.SelectedProduct

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open Export
open ExportGeometry
open Harmonic (X volumeMeasure)
open Initial.Annulus (Parameters)
open Registration.UnitTime (domain sign)
open Strategy (Sign)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P}
    (R : SelectedProduct.{u} N D 1) (b : Bool)

theorem exported_normal (q : R.M) : (R.exported b).T q = sign b • normal A₄ R.g R.t q :=
  (R.exported_fields b).2.2.2.2.2.1 q

/-- The length of the curvature is the one of the forward clock. -/
theorem exported_curvature (q : R.M) :
    (R.exported b).slab.curvatureLength q = R.slab.maximal.curvatureLength q :=
  observer_norm_even _ _ _ (sign_square b) (R.exported_normal b q) _

/-- The curvature norm on the fibre at `τ` is the one of the framed product at `qτ`. -/
theorem exported_curvatureSize (s : domain b) : (R.exported b).curvatureSize s =
    (R.slab.framed R.label).leafNorm (sign b * s.val) 2 (R.slab.framed R.label).R := by
  have h := R.exported_match b R.label_prefix s
  refine (h.norm _ 2).trans ?_
  rw [Optical.Lapse.Framed.leafNorm,(R.slab.framed R.label).leaf_volume h.time]
  refine congrArg (fun f => eLpNorm f 2 _) (funext fun x => ?_)
  have hz : ((sign b * s.val,x) : Bel.ChartPoint) ∈ Optical.Lapse.slab 1 := ⟨h.time,mem_univ x⟩
  have he : R.slab.coords R.label (sign b * s.val,x) = ((R.exported b).label s x).val :=
    (R.coords_eq hz).trans (R.exported_value b s x).symm
  refine (R.exported_curvature b _).trans ((R.slab.R_length _).symm.trans
    ((congrArg (R.slab.len R.slab.R) he.symm).trans ?_))
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ =>
    congrArg (· ^ 2) (R.slab.framed_R R.label hz a).symm)

end Curvature.LowReference.Selected.SelectedProduct
