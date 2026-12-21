import Curvature.Graph.SmoothMap.Labels.Estimates
import Curvature.Graph.SmoothMap.Basic

/-!
# Label jets for a varying clock and height

Lemma 28.23 (`st:fd030-3:smooth-map`). Use the same linear
representatives on every working chart and its extended domain.
The clock shifts just the scalar entry. The second weak derivatives
are taken in the working chart and obey the linear laws a.e.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (read working extended patch larger label)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

section
variable (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k)

theorem read_add (i : Labels.Index S) (u v : D.core.XSpace δ) :
    read S i (rep D hd d (u+v)) = read S i (rep D hd d u) + read S i (rep D hd d v) := by
  rw [rep_add]
  rfl

theorem read_smul (i : Labels.Index S) (t : ℝ) (u : D.core.XSpace δ) :
    read S i (rep D hd d (t • u)) = t • read S i (rep D hd d u) := by
  rw [rep_smul]
  rfl

theorem read_diff (i : Labels.Index S) (u : D.core.XSpace δ) {x : X} (hx : x ∈ working S i) :
    DifferentiableAt ℝ (read S i (rep D hd d u)) x :=
  ((read_contDiff S D hd d i u).contDiffAt
    ((label S i).open_target.mem_nhds (Labels.working_target S i hx))).differentiableAt one_ne_zero

end

private theorem jet_bound {U : Type*} [NormedAddCommGroup U]
    (z : Rectangle.Domain U) {C r : ℝ} {a : Slope} (hc : 1 ≤ C)
    (hr : ‖r‖ ≤ C * ‖z.snd‖) (ha : ‖a‖ ≤ C * ‖z.snd‖) :
    ‖(z.fst+r,a)‖ ≤ (1+C) * ‖z‖ := by
  rw [Prod.norm_def,WithLp.prod_norm_eq_of_L1]
  have h := mul_nonneg (zero_le_one.trans hc) (norm_nonneg z.fst)
  exact max_le ((norm_add_le _ _).trans (by linarith [norm_nonneg z.snd]))
    (by linarith [norm_nonneg z.fst,norm_nonneg z.snd])

def input (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (d : D.Member hg k) (hc : E.Controlled g Λ) (i : Labels.Index S) :
    Input (patch S i) (1/2-δ) (Rectangle.Domain (D.core.XSpace δ))
      (1+Labels.constant S D hd Λ) where
  e z x := (z.fst + read S i (rep D hd d z.snd) x, fderiv ℝ (read S i (rep D hd d z.snd)) x)
  Q z := Graph.second (working S i) (read S i (rep D hd d z.snd))
  one := le_add_of_nonneg_right (zero_le_one.trans (Labels.one_le_constant S D hd Λ))
  e_cont z := by
    have hu := read_contDiff S D hd d i z.snd
    exact (continuousOn_const.add hu.continuousOn).prodMk
      (hu.continuousOn_fderiv_of_isOpen (label S i).open_target le_rfl) |>.mono
        (Labels.working_target S i)
  e_add u v := by
    intro x hx
    dsimp only
    rw [WithLp.add_snd,WithLp.add_fst,read_add,Pi.add_apply,Pi.add_apply,
      fderiv_add (read_diff S D hd d i u.snd hx) (read_diff S D hd d i v.snd hx)]
    exact Prod.ext (by dsimp; ring) rfl
  e_smul t u := by
    intro x hx
    dsimp only
    rw [WithLp.smul_snd,WithLp.smul_fst,read_smul,Pi.smul_apply,Pi.smul_apply,
      fderiv_const_smul (read_diff S D hd d i u.snd hx)]
    exact Prod.ext (smul_add ..).symm rfl
  e_bound z x hx :=
    jet_bound z (Labels.one_le_constant S D hd Λ) (rep_bound S D hd d Λ z.snd _)
      (slope_bound S D hd d hc i z.snd (Labels.working_target S i hx))
  slope_three z := (weak_bounds S D he hr hd d hc i z.snd).1.trans (ambient_size z)
  Q_add u v := by
    rw [WithLp.add_snd,read_add]
    exact second_add (chart_local S D hd d i u.snd) (chart_local S D hd d i v.snd)
  Q_smul t u := by
    rw [WithLp.smul_snd,read_smul]
    exact second_smul t (chart_local S D hd d i u.snd)
  Q_mem z := second_mem (patch S i) _ (chart_local S D hd d i z.snd)
    ((weak_bounds S D he hr hd d hc i z.snd).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top))
  Q_bound z := (weak_bounds S D he hr hd d hc i z.snd).2.trans (ambient_size z)

variable (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ)
    (i : Labels.Index S)

theorem input_e (z : Rectangle.Domain (D.core.XSpace δ)) (x : X) :
    (input S D he hr hd d hc i).e z x =
      (z.fst + read S i (rep D hd d z.snd) x,fderiv ℝ (read S i (rep D hd d z.snd)) x) := rfl

theorem input_Q (z : Rectangle.Domain (D.core.XSpace δ)) :
    (input S D he hr hd d hc i).Q z =
      Graph.second (working S i) (read S i (rep D hd d z.snd)) := rfl

theorem input_extended (T p : ℝ) {z : Rectangle.Domain (D.core.XSpace δ)} {x : X}
    (hz : z ∈ Rectangle.openSet _ (T/4) (radius T p (Labels.constant S D hd Λ)))
    (hx : x ∈ extended S i) :
    |((input S D he hr hd d hc i).e z x).1| < T/2 ∧
      ‖((input S D he hr hd d hc i).e z x).2‖ < p := by
  let C := Labels.constant S D hd Λ
  have hp := zero_lt_one.trans_le (Labels.one_le_constant S D hd Λ)
  have hlt : C * ‖z.snd‖ < min (T/4) p := by
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp hz.2
  rw [input_e]
  have hv := rep_bound S D hd d Λ z.snd ((label S i).symm x)
  rw [Real.norm_eq_abs] at hv
  refine ⟨(abs_add_le ..).trans_lt ?_,(slope_bound S D hd d hc i z.snd
    (Labels.extended_target S i hx)).trans_lt (hlt.trans_le (min_le_right _ _))⟩
  have h₀ : |z.fst| < T/4 := hz.1
  have h₁ := hv.trans_lt (hlt.trans_le (min_le_left _ _))
  change |z.fst| + |rep D hd d z.snd ((label S i).symm x)| < T/2
  linarith

theorem input_open (T p : ℝ) {z : Rectangle.Domain (D.core.XSpace δ)} {x : X}
    (hz : z ∈ Rectangle.openSet _ (T/4) (radius T p (Labels.constant S D hd Λ)))
    (hx : x ∈ working S i) :
    |((input S D he hr hd d hc i).e z x).1| < T/2 ∧
      ‖((input S D he hr hd d hc i).e z x).2‖ < p :=
  input_extended S D he hr hd d hc i T p hz (Labels.working_sub S i hx)

end Curvature.Graph.SmoothMap
