import Curvature.WaveAtlas.Compare.Transport

/-!
# Metric comparison in product labels

Lemma 132.26 (`st:fd203-3:compare`). A local wave model is
allowed to vary from point to point. The proof transports the
second form as well as the metric. The comparison along a label
uses the common L and J throughout the time segment.
-/

open Filter Module Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Real Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Compare
open Sobolev (axis)
open Weighted (X)
open Einstein (metric point spacePart Sym)
open NormalFoliation (Block Data box box_atlas)
open Forms (K₂ C₂)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {L J : ℝ} {I : Opens ℝ} {d : Data (E := E) I M} {q : I × M}
    {χ : OpenPartialHomeomorph M E} {s : I} {x : M}
local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

theorem Coordinates.length
    (C : Coordinates L J (Atlas.coefficients (box s χ) d.metric) (s.val,χ x))
    (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source) :
    (d.riemannian s s.property).tensorNorm (Tensor.ofFormField (d.second s) x) ≤ K₂ L J := by
  let e := C.frame hχ hx
  let b := (RicciCoordinates.basis 3).map e.symm
  let L' := (d.riemannian s s.property).flat x
  have he (i) : C.frame hχ hx (b i) = axis i := by
    change e (b i) = _
    rw [show b = _ from rfl,Basis.map_apply,e.apply_symm_apply]
    exact RicciCoordinates.basis_apply i
  have hm : (Matrix.of fun i j => L' (b i) (b j)) = Einstein.spatial (C.G (C.F (s.val,χ x))).val := by
    ext i j
    change d.h s x (b i) (b j) = _
    rw [C.h_frame hχ hx,he,he,Forms.h_axis]
  letI := tangent_finite S x
  refine Forms.length_le (H := L') (d.second s x).toBilinForm b C.wave.positive C.wave.first_pos
    ((d.riemannian s s.property).symm x) ?_ ?_
  · rw [hm]
    exact C.wave.spatial_entry C.maps
  · intro i j
    rw [ContinuousLinearMap.toBilinForm_apply,C.k_frame hχ hx,he,he]
    exact C.wave.k_entry C.maps i j

theorem comparison (d : Data (E := E) I M) (hE : finrank ℝ E = 3)
    (h₀ : (0:ℝ) ∈ I) (hw : ∀ q, Nonempty (Model d L J q)) (s : I) (x : M) :
    (L⁻¹ ≤ d.n (s.val,x) ∧ d.n (s.val,x) ≤ L) ∧
    (d.riemannian s s.property).tensorNorm (Tensor.ofFormField (d.second s) x) ≤ K₂ L J ∧
    ∀ v : TangentSpace S x,
      Real.exp (-(C₂ L J * |s.val|)) * d.h 0 x v v ≤ d.h s x v v ∧
        d.h s x v v ≤ Real.exp (C₂ L J * |s.val|) * d.h 0 x v v := by
  let χ := chartAt E x
  have hχ : χ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨R⟩ := hw (s,x)
  refine ⟨?_,(R.coordinates hE s hχ hx).length hχ hx,fun v => ?_⟩
  · rw [R.lapse_eq hE]
    exact R.wave.lapse_bounds (R.maps R.mem)
  · have hs : uIcc 0 s.val ⊆ (I : Set ℝ) := d.interval.uIcc_subset h₀ s.property
    have hh := along (L := L) (J := J) (t := s.val) (x := χ x) (d.block s hχ)
      (fun _ ht => ⟨hs ht,χ.map_source hx⟩)
      (fun t ht => (hw (⟨t,hs ht⟩,x)).map fun R => R.coordinates hE s hχ hx)
      (Atlas.differential hχ hx v)
    simp only [Data.spatialIn,Atlas.coefficients_apply hχ hx,
      ContinuousLinearEquiv.symm_apply_apply] at hh
    exact hh

end Curvature.WaveAtlas.Compare
