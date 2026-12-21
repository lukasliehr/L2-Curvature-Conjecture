import Curvature.Geometry.Temporal.Interior.Metric
import Curvature.Geometry.Temporal.Regularity.Operations

/-!
# Evolution in the ambient model chart

For `st:fd010-1:normal-velocity`, specialize along-map differentiation
to a vector space. Regularity of the map and the section in any
maximal-atlas chart follows by smooth postcomposition in that chart.
-/

open Filter Set Manifold IsManifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Interior

open Chart AlongMap NormalEvolution
open Parameter (OnBoxes)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {O : Set (Param d)} {Y T : Param d → E} {z : Param d}

local notation "I" => 𝓘(ℝ,E)

abbrev vector (Y T : Param d → E) : Field E Y := fun z => T z

theorem coords_model (χ : OpenPartialHomeomorph E E) :
    coords χ (vector Y T) = fun z => fderiv ℝ χ (Y z) (T z) := by
  funext z
  rw [coords,mfderiv_eq_fderiv]
  rfl

theorem chart_smooth {χ : OpenPartialHomeomorph E E} (hχ : χ ∈ maximalAtlas I ∞ E) :
    ContDiffOn ℝ ∞ χ χ.source :=
  contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas hχ)

theorem chart_regular (hy : OnBoxes O Y)
    {χ : OpenPartialHomeomorph E E} (hχ : χ ∈ maximalAtlas I ∞ E) :
    OnBoxes (O ∩ Y ⁻¹' χ.source) (χ ∘ Y) := by
  intro K V hK hn hv hs
  exact (hy K V hK hn hv (hs.trans inter_subset_left)).comp χ.open_source (chart_smooth hχ)
    (fun _ hw => (hs hw).2)

theorem vector_regular (hy : OnBoxes O Y) (ht : OnBoxes O T)
    {χ : OpenPartialHomeomorph E E} (hχ : χ ∈ maximalAtlas I ∞ E) :
    OnBoxes (O ∩ Y ⁻¹' χ.source) (coords χ (vector Y T)) := by
  rw [coords_model]
  intro K V hK hn hv hs
  have hr := hs.trans inter_subset_left
  have hd := (chart_smooth hχ).fderiv_of_isOpen χ.open_source (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  exact ((hy K V hK hn hv hr).comp χ.open_source hd (fun _ hw => (hs hw).2)).clm_apply
    (ht K V hK hn hv hr)

theorem velocity_eq (hy : DifferentiableAt ℝ Y z) (v : Param d) :
    velocity E Y v z = part v Y z := by
  rw [velocity,mfderiv_eq_fderiv]
  exact hy.lineDeriv_eq_fderiv.symm

theorem tangent_eq (hy : DifferentiableAt ℝ Y z) (i : Fin d) :
    tangent E Y i z = fderiv ℝ (fun y => Y (z.1,y)) z.2 (Sobolev.axis i) := by
  rw [tangent,velocity_eq hy,space,Parameter.part_space]
  have hd : DifferentiableAt ℝ (fun y : Sobolev.Domain d => (z.1,y)) z.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have h : DifferentiableAt ℝ (fun y => Y (z.1,y)) z.2 := hy.comp z.2 hd
  change lineDeriv ℝ (fun y => Y (z.1,y)) z.2 (Sobolev.axis i) = _
  exact h.lineDeriv_eq_fderiv

variable [FiniteDimensional ℝ E] {B : E → Form E}

theorem coefficients_refl (B : E → Form E) :
    Atlas.coefficients (OpenPartialHomeomorph.refl E) (field B) = B := by
  funext x
  ext u v
  change B x (mfderiv I I (id : E → E) x u) (mfderiv I I (id : E → E) x v) = _
  rw [mfderiv_id]
  rfl

theorem D_model (hB : IsMetricOn B univ) (v : Param d) (V : Field E Y) :
    D (smooth hB) v V z = coordinateD (christoffel B) Y v (fun y => (V y : E)) z := by
  let χ := OpenPartialHomeomorph.refl E
  let hχ : χ ∈ maximalAtlas I ∞ E := chart_mem_maximalAtlas (Y z)
  have he : coords χ V = (fun y => (V y : E)) := by
    funext y
    change mfderiv I I (id : E → E) (Y y) (V y) = _
    rw [mfderiv_id]
    rfl
  change (Atlas.differential hχ (mem_chart_source E (Y z))).symm
    (coordinateD (christoffel (Atlas.coefficients χ (field B))) Y v (coords χ V) z) = _
  rw [he,Atlas.differential_symm_apply,coefficients_refl]
  change mfderiv I I (id : E → E) (Y z) _ = _
  rw [mfderiv_id]
  rfl

end Curvature.Temporal.Interior
