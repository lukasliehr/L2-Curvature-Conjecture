import Curvature.Harmonic.Finish.Energy.Divergence
import Curvature.Harmonic.Finish.Energy.Test
import Curvature.Harmonic.Finish.Product.Calculus

/-!
# Correction of one coordinate in energy space

For `st:fd019-3:finish-chart`, solve first with the column of q − I
as the divergence source. The smooth representative then satisfies
the classical equation. Each differentiated energy inequality has
constant one, independently of the higher derivatives of q.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.Finish
open Sobolev Extension.Ball.Density
open RicciCoordinates (Mat part)

namespace Energy

open Elliptic.QuotientEnergy

variable {q : X → Mat 3} {v : Elliptic.DotH1 ℝ ℝ} {e : X} {U : X → X}

private theorem balance (h : Elliptic.WindowEnergy.Bounds q (1/2) (3/2))
    (he : Equation q v.gradient 0 (fun x => euclideanOperator (q x - 1) e))
    (hp : MemLp (fun x => euclideanOperator (q x - 1) e) 2 volume)
    (hu : U =ᵐ[volume] v.gradient) (φ : Elliptic.Test ⊤) :
    (∫ x, ⟪(U + (fun y => euclideanOperator (q y - 1) (e + U y))) x,
      classicalGradient φ x⟫) = 0 := by
  let P := fun x => euclideanOperator (q x - 1) e
  have hm := (Lp.memLp _).ae_eq (h.action_ae v.gradient)
  have heq : U + (fun y => euclideanOperator (q y - 1) (e + U y)) =ᵐ[volume]
      Elliptic.QuotientEnergy.act q v.gradient + P := by
    filter_upwards [hu] with x hx
    simp only [Pi.add_apply, map_add, hx, P, matrix_sub_one, Elliptic.QuotientEnergy.act]
    abel
  refine Eq.trans (integral_congr_ae (heq.mono fun _ hx => congrArg (fun z => ⟪z,_⟫) hx)) ?_
  rw [pair_add hm hp (Homogeneous.gradient_mem φ), he φ]
  simp

private theorem pointwise_column (hq : ContDiff ℝ ∞ q) (hU : ContDiff ℝ ∞ U)
    (he : ∀ φ : Elliptic.Test ⊤, (∫ x, ⟪(U + (fun y => euclideanOperator (q y - 1)
      (e + U y))) x,classicalGradient φ x⟫) = 0) (x : X) :
    ∑ a, part a (fun y => (euclideanOperator (q y) (e + U y)) a) x = 0 := by
  let F := fun y => euclideanOperator (q y - 1) (e + U y)
  have hF : ContDiff ℝ ∞ F :=
    action_smooth (P := q - 1) (hq.sub contDiff_const) (contDiff_const.add hU)
  have hcoord (a : Fin 3) : (fun y => (euclideanOperator (q y) (e + U y)) a) =
      fun y => (U + F) y a + e a := by
    funext y
    have hh : euclideanOperator (q y) (e + U y) = (U + F) y + e := by
      simp only [Pi.add_apply,F,matrix_sub_one]
      abel
    rw [hh]
    rfl
  simp_rw [hcoord]
  simp only [part,fderiv_add_const]
  exact divergence_zero (hU.add hF) he x

end Energy

/-- Smooth scalar correction, with the pointwise equation and the
ordered H² bound for its gradient against the full perturbation flux. -/
theorem energy_column {q : X → Mat 3} (hq : ContDiff ℝ ∞ q) (hs : ∀ x, (q x).IsSymm)
    (hb : ∀ x, ‖q x - 1‖ ≤ 1/2) (hk : HasCompactSupport (q - 1)) (i : Fin 3) :
    ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧
      (∀ x, ∑ a, part a (fun y => (euclideanOperator (q y) (axis i + D₁ u y)) a) x = 0) ∧
      let U := D₁ u
      let F := fun x => euclideanOperator (q x - 1) (axis i + U x)
      OrderedData ⊤ 2 2 U (D₁ U) (D₂ U) ∧ OrderedData ⊤ 2 2 F (D₁ F) (D₂ F) ∧
      h2 univ U ≤ h2 univ F ∧
      ∀ l : List (Fin 3), (eLpNorm (directional (l.map axis) U) 2 volume).toReal ≤
        (eLpNorm (directional (l.map axis) F) 2 volume).toReal := by
  let P := fun x => euclideanOperator (q x - 1) (axis i)
  have hq' : ContDiff ℝ ∞ (q-1) := hq.sub contDiff_const
  have hP : ContDiff ℝ ∞ P := action_smooth hq' (contDiff_const (c := axis i))
  have hkP : HasCompactSupport P := action_compact hk (fun _ => axis i)
  have h := Energy.bounds hq hs hb
  obtain ⟨v,he⟩ := Energy.solve_flux h hP hkP
  have hv := Energy.all_orders (Energy.coefficients hq hs hb hk) he hP hkP
  obtain ⟨u,hu,_,hu'⟩ := Energy.representative hv
  let U := D₁ u
  let F := fun x => euclideanOperator (q x - 1) (axis i + U x)
  have hU : ContDiff ℝ ∞ U := Elliptic.classicalGradient_smooth hu
  have hF : ContDiff ℝ ∞ F := action_smooth hq' ((contDiff_const (c := axis i)).add hU)
  have hkF : HasCompactSupport F := action_compact hk (fun x => axis i + U x)
  have hd := Energy.balance h he (hP.continuous.memLp_of_hasCompactSupport hkP) hu'
  have hu₂ := Energy.ordered hU (fun l => by
    obtain ⟨w,hw⟩ := Energy.word_energy hv hU hu' l
    exact (Lp.memLp w.gradient).ae_eq hw.symm)
  have hf₂ := Energy.ordered hF (fun l =>
    (directional_contDiff hF _).continuous.memLp_of_hasCompactSupport (compact_directional hF hkF _))
  have hh := Energy.word_bound hv hU hu' hF hkF hd
  exact ⟨u,hu,Energy.pointwise_column hq hU hd,hu₂,hf₂,Energy.h2_bound hU hF hu₂ hf₂ hh,hh⟩

end Curvature.Harmonic.Finish
