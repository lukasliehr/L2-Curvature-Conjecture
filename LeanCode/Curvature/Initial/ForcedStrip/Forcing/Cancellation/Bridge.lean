import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Basic
import Curvature.Initial.Structure.Commutator.Lapse
import Curvature.Initial.ForcedStrip.LapseMultipliers.Split

/-!
# Leaf divergence and the adjusted trace in the interior

The ambient trace is the sum of the two tangent entries and the
normal entry by the strip frame resolution. For the tangential flux
in `st:initial-angular:r-forcing`, the logarithmic correction cancels
the normal entry.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace Bridge
open LocalLevels (dP normalAction)

section
variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace A] [ChartedSpace V A] [IsManifold 𝓘(ℝ,V) ∞ A]
    {g : BilinearField 𝓘(ℝ,V) A} {U : Set A} {u : A → ℝ}
    (D : LocalLevels.Data g U u) (f : A → ℝ) {y : A}

theorem flux_value (y : A) :
    D.flux f y = (LocalLevels.lapse g u y * D.mean y) • dP g u f y -
      (2:ℝ) • (LocalLevels.lapse g u y • D.shape y (dP g u f y)) := rfl

theorem flux_tangent (hy : y ∈ U) :
    mvfderiv 𝓘(ℝ,V) u y (D.flux f y) = 0 := by
  have ht : mvfderiv 𝓘(ℝ,V) u y (dP g u f y) = 0 := D.proj_tangent hy _
  rw [flux_value,map_sub,map_smul,map_smul,map_smul,ht,D.shape_tangent hy,
    smul_zero,smul_zero,smul_zero,sub_zero]

end

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {f l : Ambient → ℝ} (H : Datum τ CL ε g k F) (d : Direction w)
    (hx : x ∈ F.inside w)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "M" => Local.ambient g
local notation "φ" => (fun y => F.u (y,w))
local notation "S" => F.inside w
local notation "O" => F.S w
local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "Dₙ" => F.nScalar g w
local notation "Δ" => F.laplaceP g w

variable (G : Levels.Extension F g w (F.inside w) (fun y => F.u (y,w)))
    (hf : ContMDiffOn 𝓘(ℝ,Ambient) 𝓘(ℝ,ℝ) ∞ f (F.inside w)) (he : EqOn f l (F.inside w))

include G hx

theorem laplace_eq (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f S)
    (he : EqOn f l S) (H : Datum τ CL ε g k F) :
    G.data.levelLaplace f x = Δ l x := by
  let z : LocalLevels.level S φ (F.u (x,w)) := ⟨x,hx,rfl⟩
  exact (G.data.levelLaplace_eq _ f z).trans (G.leafLaplace_eq H.inverse z hx.1 hf
    (fun _ hy => he hy.1))

theorem action_eq (he : EqOn f l S) :
    normalAction M φ f x = Dₙ l x := by
  have hh : f =ᶠ[𝓝 x] l := (F.open_inside w).eventually_mem hx |>.mono (fun _ hy => he hy)
  rw [normalAction,act,G.normal_eq hx hx.1,Levels.model_du,hh.fderiv_eq (𝕜 := ℝ),
    F.nScalar_eq G.positive,fderivWithin_of_mem_nhds (F.strip_mem w hx)]

omit G in
include H in
theorem trace_split (A : Module.End ℝ Ambient) :
    LinearMap.trace ℝ _ A =
      (∑ i, form (g x) (A (F.leafFrame g w x i)) (F.leafFrame g w x i)) +
        form (g x) (A (N x)) (N x) := by
  let e := F.leafFrame g w x
  let b := fun u => ((form (g x)).flip u).toLinearMap
  have ha : A = (∑ i, (b (e i)).smulRight (A (e i))) + (b (N x)).smulRight (A (N x)) := by
    ext1 u
    conv_lhs => rw [← LapseMultipliers.resolve H hx.1 u]
    rw [map_add,map_sum,map_smul,LinearMap.add_apply,LinearMap.sum_apply]
    simp only [map_smul,LinearMap.smulRight_apply]
    rfl
  conv_lhs => rw [ha,map_add,map_sum]
  simp only [LinearMap.trace_smulRight]
  rfl

include H

theorem adjusted_eq {Y : TangentField Ambient Ambient} {Z : Ambient → Ambient}
    (hy : SmoothOn Y S) (ht : ∀ y ∈ S, mvfderiv I φ y (Y y) = 0)
    (hz : ∀ y ∈ S, Y y = Z y) : G.data.adjustedDiv Y x = F.divP g w Z x := by
  have hv := G.vectorD_eq hx hx.1 hy (Y := Z) (fun _ hm => hz _ hm.1)
  have hc := G.data.normal_divergence_correction hx hy ht
  rw [LocalLevels.Data.adjustedDiv,← hc,G.normal_eq hx hx.1,LocalLevels.Data.ambientDiv]
  have hh := trace_split H hx (G.data.metric.vectorDerivative Y x).toLinearMap
  refine (congrArg (· - _) hh).trans ?_
  erw [add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z => form (g x) z (F.leafFrame g w x i)) (hv _)

include hf he

theorem adjusted_flux :
    G.data.adjustedDiv (G.data.flux f) x = F.divP g w (flux F g w l) x := by
  have h₁ : SmoothOn (G.data.flux f) S :=
    (G.data.smooth_c.smul_section (G.data.smooth_dP hf)).sub_section
      ((contMDiffOn_const (c := (2:ℝ))).smul_section (G.data.smooth_Bgrad hf))
  refine adjusted_eq H hx G h₁ ?_ ?_
  · exact fun _ hy => flux_tangent G.data f hy
  · intro y hy
    rw [flux_value,G.lapse_eq hy hy.1,G.mean_eq hy hy.1,
      G.dP_eq hy hy.1 hf (b := l) (fun _ hm => he hm.1),G.shape_eq hy hy.1]
    rfl

theorem divergence_gradient :
    F.divP g w (F.dP g w l) x = Δ l x := by
  refine Eq.trans ?_ (laplace_eq hx G hf he H)
  rw [← G.data.adjusted_gradient hf hx]
  exact (adjusted_eq H hx G (G.data.smooth_dP hf) (fun _ hy => G.data.proj_tangent hy _)
    (fun _ hy => G.dP_eq hy hy.1 hf (b := l) (fun _ hm => he hm.1))).symm

end Bridge
end Curvature.Initial.ForcedStrip.Forcing
