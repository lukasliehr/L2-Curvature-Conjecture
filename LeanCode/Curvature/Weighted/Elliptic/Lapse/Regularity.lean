import Curvature.Weighted.Elliptic.Lapse.Basic
import Curvature.Weighted.Elliptic.Smooth

/-!
# Smooth representatives for smooth sources

Proposition `sc:weighted-elliptic:normalized-lapse`. On each
coordinate neighborhood the continuous central representative
agrees pointwise with the local smooth solution. This identifies
both the global smooth function and its classical equation.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic (laplacian volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "L" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}


namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f : M → ℝ} (hV : A.Potential V)

set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 520000


theorem classical_of_operator {u : M → ℝ} (hu : LocalScalar 2 u) (hc : Continuous u)
    (hs : ContMDiff I L ∞ f) (he : operator hg V u =ᵐ[A.μ] f) (hV : A.Potential V) :
    ContMDiff I L ∞ u ∧ ∀ x, -laplacian hg u x + V x * u x = f x := by
  letI : (volumeMeasure hg).IsOpenPosMeasure :=
    ⟨fun _ ho hn => (Coarea.volume_open_pos (EuclideanSpace.basisFun (Fin 3) ℝ) hg ho hn).ne'⟩
  have H (c : OpenPartialHomeomorph M X) (hχ : c ∈ maximalAtlas I ∞ M) :
      ContMDiffOn I L ∞ u c.source ∧ ∀ x ∈ c.source, -laplacian hg u x + V x * u x = f x := by
    have hj : Operator.localJ g V u c =ᵐ[volume.restrict c.target] f ∘ c.symm :=
      (operator_chart_any hg hu c hχ).symm.trans ((chart_ae hg hχ).mp (ae_restrict_of_ae he))
    obtain ⟨v,hv,hvu,hvJ,_⟩ := smooth_solution hg hχ hV.smooth.contMDiffOn hs.contMDiffOn
      (hu c hχ) hj
    have eq : EqOn u v c.source := Measure.eqOn_of_ae_eq hvu.symm hc.continuousOn
      hv.continuousOn (by rw [c.open_source.interior_eq]; exact subset_closure)
    have hreg := hv.congr eq
    refine ⟨hreg,fun x hx => ?_⟩
    have hh : u ∘ c.symm =ᶠ[𝓝 (c x)] v ∘ c.symm :=
      (c.open_target.eventually_mem (c.map_source hx)).mono fun _ hy => eq (c.map_target hy)
    rw [← Harmonic.laplace_chart hg hχ hx c.open_source (hreg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hx,
      Harmonic.laplace_local hh,Harmonic.laplace_chart hg hχ hx c.open_source (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hx,
      eq hx]
    exact hvJ x hx
  constructor
  · intro x
    exact (H _ (chart_mem_maximalAtlas x)).1.contMDiffAt
      ((chartAt X x).open_source.mem_nhds (mem_chart_source X x))
  · intro x
    exact (H _ (chart_mem_maximalAtlas x)).2 x (mem_chart_source X x)

theorem centralValue_mem (x : A.Space 2 (-1/2)) :
    A.MemScalar 2 (-1/2) (A.centralValue x) :=
  (A.exists_repr hg le_rfl).mpr ⟨x,(A.centralValue_ae x).symm⟩

theorem inverse_smooth (hf : A.EnergySource f) (hs : ContMDiff I L ∞ f) :
    let u := A.centralValue (A.inverse hV (A.sourceClass hf))
    ContMDiff I L ∞ u ∧ ∀ x, -laplacian hg u x + V x * u x = f x := by
  let y := A.sourceClass hf
  let z := A.inverse hV y
  have he := A.J_repr_of_ae hV z (A.centralValue_ae z).symm
  rw [show A.J hV z = y from A.J_inverse hV y] at he
  exact A.classical_of_operator (A.centralValue_mem z).1 (A.centralValue_continuous z) hs
    (he.symm.trans (A.sourceClass_repr hf)) hV

theorem correction_smooth : ContMDiff I L ∞ (A.correction hV) :=
  (A.inverse_smooth hV hV.weighted hV.smooth).1

theorem lapse_smooth : ContMDiff I L ∞ (A.lapse hV) :=
  contMDiff_const.sub (A.correction_smooth hV)

theorem psi_smooth : ContMDiff I L ∞ (A.psi hV) :=
  (A.inverse_smooth A.zero_potential hV.weighted hV.smooth).1

theorem correction_eq (x : M) :
    -laplacian hg (A.correction hV) x + V x * A.correction hV x = V x :=
  (A.inverse_smooth hV hV.weighted hV.smooth).2 x

theorem psi_eq (x : M) : -laplacian hg (A.psi hV) x = V x := by
  have hh := (A.inverse_smooth A.zero_potential hV.weighted hV.smooth).2 x
  rwa [Pi.zero_apply,zero_mul,add_zero] at hh

end AtlasData
end Curvature.Weighted.Elliptic
