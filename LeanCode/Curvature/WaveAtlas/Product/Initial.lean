import Curvature.WaveAtlas.Product.Block
import Curvature.WaveAtlas.Compare.Transport

/-!
# Initial forms in the normal product

On a clock level the chart differential at time zero is exactly
the differential of the original spatial chart, inserted with zero
time component. Pulling back both forms therefore recovers the
same tensors as the unfilled datum.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X metricMatrix)
open Einstein (point spacetime spacePart)
open NormalFoliation (Data)
open Sobolev (axis)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

omit [IsManifold S ∞ Y] in
private theorem from_matrix {χ : OpenPartialHomeomorph Y X} (hχ : χ ∈ maximalAtlas S ∞ Y)
    {x : Y} (hx : x ∈ χ.source) (g : BilinearField S Y) (F : Chart.Form X)
    (he : ∀ i j, F (axis i) (axis j) = metricMatrix χ g (χ x) i j)
    (u v : TangentSpace S x) :
    F (Atlas.differential hχ hx u) (Atlas.differential hχ hx v) = g x u v := by
  have hh : F = Curvature.Atlas.coefficients χ g (χ x) := by
    ext a b
    rw [← Sobolev.sum_coord_axis a,← Sobolev.sum_coord_axis b]
    simp only [map_sum,map_smul,sum_apply,smul_apply,he]
    rfl
  rw [hh,Curvature.Atlas.coefficients_apply hχ hx,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

namespace PatchFamily

variable [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {P : Input L A Λ M B} {C : Cutoffs L}
    {Q : PatchFamily P C T J} {ha : 0 < a} {α : A}

theorem representation {d : Data (E := X) (interval a) Y}
    (h : Q.Agrees ha α d.metric) : Q.Representation a ha α d.metric :=
  ⟨d.lorentzian,fun i p hp u v => by rw [h i p hp]; rfl⟩

namespace Representation
variable {d : Data (E := X) (interval a) Y}
    (h : Q.Representation a ha α d.metric) (hT : 2*a < T)

def model (h : Q.Representation a ha α d.metric) (hT : 2*a < T)
    (p : OpenSlab a Y) (i : L.Patches) (hi : p.2 ∈ L.U i) :
    Compare.Model d (2*Λ) J p where
  U := (Q.chart a ha α i).source
  O := Einstein.Iteration.openSlab (2*T)
  Y := Q.chart a ha α i
  G := Q.G α i
  openSet := (Q.chart a ha α i).open_source
  mem := (Q.domain_label ha hT α i p).mpr hi
  wave := (Q.patch α i).form_setting
  smooth := Q.chart_smooth ha α i
  maps := Q.chart_maps ha hT α i
  clock := fun _ _ => rfl
  isometry := fun p hp => h.pull i p ((Q.domain_label ha hT α i p).mp hp)

include h hT

theorem unit (x : Y) : d.n (0,x) = 1 := by
  obtain ⟨i,hi⟩ := L.U_cover x
  let R := h.model hT (center ha,x) i hi
  have he := R.lapse_eq (by simp [Harmonic.X])
  change d.n (0,x) = Einstein.NormalFlow.lapse (Q.G α i) (Q.chart a ha α i (center ha,x)) at he
  rw [Q.chart_initial] at he
  exact he.trans ((Q.patch α i).lapse_zero _)

theorem initial_forms (x : Y) (u v : TangentSpace S x) :
    d.h 0 x u v = P.g α x u v ∧ d.second 0 x u v = P.k α x u v := by
  obtain ⟨i,hi⟩ := L.U_cover x
  let R₀ := h.model hT (center ha,x) i hi
  have hx : L.θ i x ∈ Domains.O r R i :=
    Domains.Ω_sub L.r_mem.1 R i (Domains.F_sub L.r_mem.1 R i (subset_closure hi.2))
  have he := C.agree (P.g α) (P.k α) i hx
  have hd : finrank ℝ X = 3 := by simp [Harmonic.X]
  have hv (w : TangentSpace S x) : spacePart
      (mvfderiv A₄ R₀.Y (center ha,x) (0,w)) = Atlas.differential (L.θ_atlas i) hi.1 w := by
    change spacePart (mvfderiv A₄ (Q.chart a ha α i) (center ha,x) (0,w)) = _
    rw [Q.chart_initial_deriv ha hT α i x hi,Einstein.spacePart_point]
  have hz : R₀.Y (center ha,x) = point 0 (L.θ i x) := Q.chart_initial ha α i x
  have h₁ := R₀.h_map hd u v
  have h₂ := R₀.k_map hd u v
  rw [hv,hv,hz] at h₁ h₂
  constructor
  · refine h₁.trans (from_matrix (L.θ_atlas i) hi.1 _ _ ?_ u v)
    intro l m
    exact ((Q.patch α i).h_zero _ l m).trans (congrFun (congrFun he.1 l) m)
  · refine h₂.trans (from_matrix (L.θ_atlas i) hi.1 _ _ ?_ u v)
    intro l m
    exact ((Q.patch α i).k_zero _ l m).trans (congrFun (congrFun he.2 l) m)

theorem first : d.h 0 = P.g α := by
  funext x
  ext u v
  exact (h.initial_forms hT x u v).1

theorem second : d.second 0 = P.k α := by
  funext x
  ext u v
  exact (h.initial_forms hT x u v).2

end Representation
end PatchFamily
end Curvature.WaveAtlas
