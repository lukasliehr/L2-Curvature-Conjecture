import Curvature.Graph.CoefficientFormula.Identity
import Curvature.Graph.FirstJets

/-!
# The weak graph equation on label patches

The affine formula of `st:fd030-3:coefficients` uses the ordinary
first derivative of the C¹ representative. The weak Hessian is
symmetric almost everywhere, and any representative of its class
gives the same local fourth-power integrable mean curvature.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.Graph.SpatialFlow
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram good)

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Strip (metric matrix path key)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z) {t : ℝ}

def timelike : Set Param :=
  {z ∈ Einstein.NormalFlow.box Z.c.T univ |
    metric O α i (path O α i z) (timeVector (path O α i) z) (timeVector (path O α i) z) < 0}

theorem timelike_open : IsOpen (timelike O α i) := by
  have hh := Strip.path_smooth O α i
  have hm := (FirstJets.metric_on O α i).smooth.comp hh
    (fun z hz => FirstJets.path_mem_open O α i hz.1 z.2)
  have ht := (hh.fderiv_of_isOpen (SpatialFlow.open_box _) (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1:ℝ),(0:X))))
  exact ((hm.clm_apply ht).clm_apply ht).continuousOn.isOpen_inter_preimage
    (SpatialFlow.open_box _) isOpen_Iio

variable {Ω : Weighted.Region} {f : X → ℝ} {a : X → Slope} {H : X → Hess}

theorem weak_eq (h : ∀ x ∈ Ω, f x ∈ Strip.times Z) (H : X → Hess) :
    EqOn (weakMean (metric O α i) (path O α i) f H)
      (fun x => leading O α i x (f x,fderiv ℝ f x) (H x) +
        lower O α i x (f x,fderiv ℝ f x)) Ω :=
  fun x hx => jetMean_eq O α i (Strip.time_flow Z (h x hx)) x _ _

theorem weak_formula (hΩ : (Ω : Set X) ⊆ Labels.extended Z.selection i)
    (hf : ContDiffOn ℝ 1 f Ω) (hw : LocalW2 Ω 4 f) (ht : ∀ x ∈ Ω, f x ∈ Strip.times Z)
    (hp : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a) :
    let Q := Graph.second Ω f
    let m := weakMean (metric O α i) (path O α i) f Q
    (∀ᵐ x ∂Weighted.vol Ω, ∀ v w, Q x v w = Q x w v) ∧
      Green.LocalLp volume Ω 4 m ∧ Green.LocalLp volume Ω 3 m ∧
      ∀ {a : X → Slope} {H : X → Hess}, WeakTwo Ω 4 f a H →
        m =ᵐ[Weighted.vol Ω] fun x => leading O α i x (f x,fderiv ℝ f x) (H x) +
          lower O α i x (f x,fderiv ℝ f x) := by
  intro Q m
  have h₀ : Green.LocalLp volume Ω 4 m := jetMean_local (FirstJets.metric_on O α i)
    (timelike_open O α i) ((Strip.path_smooth O α i).mono fun _ hz => hz.1)
    (fun z hz => FirstJets.path_mem_open O α i hz.1.1 z.2) (fun _ hz => hz.2)
    hf (fun x hx => ⟨⟨Strip.time_flow Z (ht x hx),trivial⟩,
      FirstJets.time_negative O α i (ht x hx) (hΩ hx)⟩)
    (fun x hx => FirstJets.induced_pos O α i (ht x hx) (hΩ hx) (hp x hx)) hw.weakTwo
  refine ⟨hw.weakTwo.symmetric,h₀,h₀.mono_exponent (by norm_num),fun {a H} hH => ?_⟩
  exact (jetMean_congr _ _ hw.weakTwo hH).trans
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => weak_eq O α i ht H hx)

end Curvature.Graph.CoefficientFormula
