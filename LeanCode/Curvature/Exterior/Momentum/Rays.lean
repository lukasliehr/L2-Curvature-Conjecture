import Curvature.Exterior.PhysicalRays.Basic
import Curvature.Exterior.RoundJets
import Curvature.Exterior.Momentum.Differentiation

/-!
# Fixed terminal labels in a round chart

For `st:fd094-2:higher-momentum`, all derivatives are taken in
the square-sum parameter space. Both the terminal position and
the initial momentum are prescribed on an open set of labels.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Momentum

open Angular (Sphere Space ChartPlane)
open RoundJets (W Index omega position U)
open PhysicalRays (Family Rays)
open ScaledPhase (Pair B)
open Graph.JetBound (finite)

set_option synthInstance.maxSize 3072

local notation "I" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

def domain : Set W := {w | w.fst ∈ B ∧ w.snd ∈ U}

theorem open_domain : IsOpen domain :=
  (ScaledPhase.open_B.preimage (WithLp.fstL 2 ℝ Space ChartPlane).continuous).inter
    (isOpen_ball.preimage (WithLp.sndL 2 ℝ Space ChartPlane).continuous)

variable {Λ R R₀ S t s L ε : ℝ} {d : ScaledPhase Λ R R₀ S}
    {X P : Family} {c : Index} {w : W} {j : ℕ}

def defect (d : ScaledPhase Λ R R₀ S) (c : Index) (t : ℝ) (w : W) :=
  d.q t w.fst (omega c w.snd)

def path {E : Type} (X : ℝ × Space × Sphere → E) (c : Index) (t : ℝ) (w : W) :=
  X (t,w.fst,omega c w.snd)

def state (X P : Family) (c : Index) (t : ℝ) (w : W) : Pair :=
  WithLp.toLp 2 (path X c t w,path P c t w)

theorem path_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ × Space × Sphere → E} {J : Set ℝ}
    (h : ContMDiffOn I 𝓘(ℝ,E) ∞ A (J ×ˢ B ×ˢ univ)) (c : Index) :
    ContDiffOn ℝ ∞ (fun z : ℝ × W => path A c z.1 z.2) (J ×ˢ domain) := by
  let f := WithLp.fstL 2 ℝ Space ChartPlane
  let g := WithLp.sndL 2 ℝ Space ChartPlane
  have hh : ContMDiffOn 𝓘(ℝ,ℝ × W) (𝓡 2) ∞
      (fun z => omega c z.2.snd) (J ×ˢ domain) :=
    (RoundJets.omega_smooth c).comp
      (g.contDiff.comp contDiff_snd).contMDiff.contMDiffOn
      fun _ hz => RoundJets.inside hz.2.2
  exact contMDiffOn_iff_contDiffOn.mp (h.comp
    (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((f.contDiff.comp contDiff_snd).contMDiff.contMDiffOn.prodMk hh))
      fun _ hz => ⟨hz.1,hz.2.1,trivial⟩)

theorem path_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ × Space × Sphere → E} {J : Set ℝ}
    (h : ContMDiffOn I 𝓘(ℝ,E) ∞ A (J ×ˢ B ×ˢ univ)) (ht : t ∈ J) (hw : w ∈ domain) :
    ContDiffAt ℝ ∞ (path A c t) w :=
  (smooth_parameter (path_smooth h c) ht).contDiffAt (open_domain.mem_nhds hw)

theorem state_at (h : Rays d s L ε X P) (ht : t ∈ Icc 0 s) (hw : w ∈ domain) :
    ContDiffAt ℝ ∞ (state X P c t) w :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm.contDiff.contDiffAt.comp w
    ((path_at h.smoothX ht hw).prodMk (path_at h.smoothP ht hw))

theorem state_jet (h : Rays d s L ε X P) (ht : t ∈ Icc 0 s) (hw : w ∈ domain)
    (u : Fin j → W) :
    iteratedFDeriv ℝ j (state X P c t) w u = WithLp.toLp 2
      (iteratedFDeriv ℝ j (path X c t) w u,iteratedFDeriv ℝ j (path P c t) w u) := by
  have hz := state_at (c := c) h ht hw
  have h₁ : iteratedFDeriv ℝ j (path X c t) w u =
      (iteratedFDeriv ℝ j (state X P c t) w u).fst :=
    DFunLike.congr_fun ((WithLp.fstL 2 ℝ Space Space).iteratedFDeriv_comp_left hz (finite j)) u
  have h₂ : iteratedFDeriv ℝ j (path P c t) w u =
      (iteratedFDeriv ℝ j (state X P c t) w u).snd :=
    DFunLike.congr_fun ((WithLp.sndL 2 ℝ Space Space).iteratedFDeriv_comp_left hz (finite j)) u
  rw [h₁,h₂]
  rfl

theorem terminal_position (h : Rays d s L ε X P) (hw : w ∈ domain) (hj : 0 < j) :
    ‖iteratedFDeriv ℝ j (path X c s) w‖ ≤ 1 := by
  let A := WithLp.fstL 2 ℝ Space ChartPlane
  have he : path X c s =ᶠ[𝓝 w] A :=
    (open_domain.eventually_mem hw).mono fun _ hz => h.terminal _ hz.1 _
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  cases j with
  | zero => omega
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ A = fun _ => A from funext fun _ =>
      A.hasFDerivAt.fderiv]
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
        (WithLp.norm_fst_le _ v).trans_eq (one_mul _).symm
    rw [iteratedFDeriv_const_of_ne hk.ne',Pi.zero_apply,norm_zero]
    exact zero_le_one

theorem initial_momentum (h : Rays d s L ε X P) (hw : w ∈ domain) (c : Index) (j : ℕ) :
    iteratedFDeriv ℝ j (path P c 0) w = iteratedFDeriv ℝ j
      (fun y : W => position c y.snd) w := by
  have he : path P c 0 =ᶠ[𝓝 w] fun y : W => position c y.snd :=
    (open_domain.eventually_mem hw).mono fun _ hz =>
      (h.initial _ hz.1 (omega c _)).trans (RoundJets.omega_val c (RoundJets.inside hz.2))
  exact (he.iteratedFDeriv ℝ j).eq_of_nhds

theorem terminal_defect (h : Rays d s L ε X P) (hs : s ∈ d.J) (hw : w ∈ domain)
    (u : Fin j → W) :
    iteratedFDeriv ℝ j (defect d c s) w u =
      iteratedFDeriv ℝ j (path P c s) w u - iteratedFDeriv ℝ j (path P c 0) w u := by
  have he : defect d c s =ᶠ[𝓝 w] path P c s - path P c 0 :=
    (open_domain.eventually_mem hw).mono fun _ hz => h.terminal_q hs hz.1 _
  have h₁ := path_at (c := c) h.smoothP (right_mem_Icc.mpr hs.1) hw
  have h₂ := path_at (c := c) h.smoothP (left_mem_Icc.mpr hs.1) hw
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_sub_apply
    (h₁.of_le (finite j)) (h₂.of_le (finite j))]
  rfl

end Curvature.Exterior.Momentum
