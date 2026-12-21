import Curvature.Registration.Family.Physical.Radius
import Curvature.Terminal.Setting

/-!
# Rescaled maximal vacuum inclusions on the terminal leaf

For the registered family the harmonic chart is taken at one
quarter of the registration radius. Both positive scalings use the
same underlying full terminal leaf and the same future orientation.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.StripWindow
open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ η r : ℝ} (W : StripWindow K v₀)

abbrev harmonicScale := W.r/4
theorem harmonicScale_pos : 0 < W.harmonicScale := div_pos W.scale (by norm_num)

abbrev j := inclusion W.J.toDomain W.t W.b
abbrev observer (x : W.Original W.b) := normal W.I W.g W.t x.val

theorem scaledLeaf (s : W.J) (hr : 0 < r) :
    DivCurl.MaximalVacuum (E := X) ((r^2)⁻¹ • W.g) (inclusion W.J.toDomain W.t s)
      (r • fun x => normal W.I W.g W.t x.val)
      (W.dev.space.slab.orientation.rescale hr) := by
  let L := W.dev.space.spacelike s
  let H := L.rescale hr
  have hv : H.ambient.Vacuum := by
    have h : H.ambient.ricciJet 0 = L.ambient.ricciJet 0 :=
      (L.ambient.connection_scaling (by positivity : 0 < (r^2)⁻¹)).2.2.2.2
    exact fun p => (congrFun h p).trans (W.dev.vacuum p)
  refine ⟨H.spatial_dim,H.ambient_dim,H.atlas,H.ambient,hv,H.embedding,H.smooth,
    H.positive,H.normal_smooth,H.unit,H.normal,H.future,?_⟩
  intro p b hb
  have ht : Initial.trace H.spatial H.k p = 0 := by
    rw [L.second_scale hr]
    exact (MaximalSlab.trace_scale L.spatial hr H.spatial L.k p).trans
      (mul_eq_zero_of_right _ (W.dev.maximal s p))
  rw [Initial.trace_components _ _ b,Initial.inverseGram] at ht
  have he : (Matrix.of fun i j => H.spatial.flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [he,Matrix.inv_eq_left_inv (Matrix.one_mul _)] at ht
  simpa only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] using! ht

theorem scaledCap (hr : 0 < r) :
    DivCurl.MaximalVacuum (E := X) ((r^2)⁻¹ • W.g) W.j (r • W.observer)
      (W.dev.space.slab.orientation.rescale hr) :=
  W.scaledLeaf W.b hr

theorem harmonicCap :
    DivCurl.MaximalVacuum (E := X) ((W.harmonicScale^2)⁻¹ • W.g) W.j
      (W.harmonicScale • W.observer) (W.dev.space.slab.orientation.rescale W.harmonicScale_pos) :=
  W.scaledCap W.harmonicScale_pos

theorem scaled_forms (hr : 0 < r) :
    inducedField S W.I W.j ((r^2)⁻¹ • W.g) = (r^2)⁻¹ • W.g₀ W.b ∧
    (W.scaledCap hr).k = r⁻¹ • W.k₀ W.b :=
  ⟨(W.dev.space.spacelike W.b).induced_scale hr,
    (W.dev.space.spacelike W.b).second_scale hr⟩

theorem harmonic_forms :
    inducedField S W.I W.j ((W.harmonicScale^2)⁻¹ • W.g) =
      (W.harmonicScale^2)⁻¹ • (W.dev.datum W.b).g ∧
    W.harmonicCap.k = W.harmonicScale⁻¹ • (W.dev.datum W.b).k :=
  W.scaled_forms W.harmonicScale_pos

theorem harmonic_factors :
    inducedField S W.I W.j ((W.harmonicScale^2)⁻¹ • W.g) =
      (16:ℝ) • inducedField S W.I W.j ((W.r^2)⁻¹ • W.g) ∧
    W.harmonicCap.k = (4:ℝ) • (W.scaledCap W.scale).k := by
  obtain ⟨h₁,h₂⟩ := W.scaled_forms W.harmonicScale_pos
  obtain ⟨h₃,h₄⟩ := W.scaled_forms W.scale
  change _ ∧ (W.scaledCap W.harmonicScale_pos).k = _
  rw [h₁,h₂,h₃,h₄,smul_smul,smul_smul]
  unfold harmonicScale
  constructor <;> congr 1 <;> ring_nf

end Curvature.Registration.StripWindow
