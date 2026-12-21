import Curvature.Registration.SmallGraph.Reference
import Curvature.Einstein.Cap
import Curvature.Geometry.TimeCut.Metric

/-!
# The one-sided model of the past region

For `st:fe001-1:graphs` use the negative of all four Cartesian
coordinates as a single inward chart on the past of the zero level.
The inclusion into the original open manifold has differential
minus the identity even on the boundary.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Scalar (Target)
open Sobolev (axis)
open Einstein.Cap (Half Face)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)

namespace Past

def region (V : Opens Target) : Opens Half :=
  ⟨{q | -q.val ∈ V},V.isOpen.preimage continuous_subtype_val.neg⟩

variable {V : Opens Target}

def into (q : region V) : V := ⟨-q.val.val,q.property⟩

theorem source (p : region V) : (extChartAt I p).source = univ := by
  rw [extChartAt_source,Opens.chartAt_eq]
  simp [mfld_simps]

theorem ambient_source (p : V) : (extChartAt D₄ p).source = univ := by
  rw [extChartAt_source,IdentityChart.source]

theorem chartD_apply (p q : region V) (v : TangentSpace I q) : chartD I p q v = v := by
  change mfderiv I D₄ (extChartAt I q) q v = v
  rw [mfderiv_extChartAt_self]
  rfl

theorem ambient_chartD (p q : V) (v : TangentSpace D₄ q) : chartD D₄ p q v = v := by
  change mfderiv D₄ D₄ (extChartAt D₄ q) q v = v
  rw [mfderiv_extChartAt_self]
  rfl

theorem atlas (V : Opens Target) : HasChartExtensions I I (id : region V → region V) := by
  intro p a b _ _
  exact ⟨id,univ,isOpen_univ,mem_univ _,contDiffOn_id,
    fun _ _ _ => by rw [source]; exact mem_univ _,fun _ _ _ => rfl⟩

theorem into_continuous : Continuous (into (V := V)) :=
  continuous_induced_rng.mpr (continuous_subtype_val.comp continuous_subtype_val).neg

theorem into_smooth : ContMDiff I D₄ ∞ (into (V := V)) := by
  intro p
  refine contMDiffAt_iff_target.mpr ⟨into_continuous.continuousAt,?_⟩
  have hc : ContMDiffAt I D₄ ∞ (extChartAt I p) p := contMDiffAt_extChartAt
  exact hc.neg

theorem extensions : HasChartExtensions I D₄ (into (V := V)) := by
  intro p a b _ _
  exact ⟨fun z => -z,univ,isOpen_univ,mem_univ _,contDiffOn_id.neg,
    fun _ _ _ => by rw [ambient_source]; exact mem_univ _,fun _ _ _ => rfl⟩

theorem into_deriv (p : region V) (v : TangentSpace I p) :
    mfderiv I D₄ into p v = -v := by
  let L : Target →L[ℝ] Target := -ContinuousLinearMap.id ℝ _
  have hx : MDifferentiableAt D₄ D₄ (extChartAt D₄ (into p)) (into p) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hy : MDifferentiableAt I D₄ (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hd := mfderiv_comp p hx (into_smooth.mdifferentiable (by simp) p)
  have he : extChartAt D₄ (into p) ∘ into = L ∘ extChartAt I p := rfl
  rw [he,mfderiv_comp _ L.differentiableAt.mdifferentiableAt hy,mfderiv_eq_fderiv,L.fderiv,
    mfderiv_extChartAt_self,mfderiv_extChartAt_self] at hd
  exact DFunLike.congr_fun hd.symm v

theorem into_invertible (p : region V) : (mfderiv I D₄ into p).IsInvertible := by
  exact ⟨(ContinuousLinearEquiv.neg ℝ : Target ≃L[ℝ] Target),
    ContinuousLinearMap.ext fun v => (into_deriv p v).symm⟩

variable {g : BilinearField D₄ V} (hg : IsLorentzian D₄ g)

def pull (g : BilinearField D₄ V) := inducedField I D₄ into g

theorem isometry (g : BilinearField D₄ V) : IsometryOn I D₄ (pull g) g univ into :=
  ⟨isOpen_univ,into_smooth.contMDiffOn,fun p _ => extensions p,fun _ _ _ _ => rfl⟩

include hg

theorem lorentzian : IsLorentzian I (pull g) := by
  refine ⟨smooth_inducedField hg.toSmoothMetric (into_smooth.mdifferentiable (by simp))
    extensions ?_,by simp,fun p => ?_⟩
  · intro p v w he
    apply (into_invertible p).injective
    apply hg.nondegenerate
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (into_invertible p).surjective z
    exact DFunLike.congr_fun he u
  · obtain ⟨L,hL⟩ := into_invertible p
    obtain ⟨b,hb⟩ := hg.frame (into p)
    refine ⟨b.map L.symm.toLinearEquiv,fun i j => ?_⟩
    rw [ContinuousLinearMap.toBilinForm_apply,pull,inducedField_apply,← hL,
      Basis.map_apply,Basis.map_apply]
    change g (into p) (L (L.symm (b i))) (L (L.symm (b j))) = _
    rw [L.apply_symm_apply,L.apply_symm_apply]
    exact hb i j

theorem vacuum (hz : hg.toSmoothMetric.Vacuum) : (lorentzian hg).toSmoothMetric.Vacuum := by
  intro p
  ext v
  rw [(lorentzian hg).toSmoothMetric.ricciJet_map hg.toSmoothMetric
    (into_smooth.mdifferentiable (by simp)) extensions rfl (fun _ _ _ => rfl),hz]
  rfl

end Past
end Curvature.Registration.SmallGraph
