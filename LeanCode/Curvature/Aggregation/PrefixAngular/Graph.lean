import Curvature.Aggregation.PrefixAngular.Buffer
import Curvature.Aggregation.PrefixOptics.Charts
import Curvature.Optical.InitialCap.Slab.CommonCap

/-!
# The transported graphs over the common buffer

For `st:fd147-3:broad`, the graph part of `depth:common-cap`. The geometry of a graph branch does
not depend on the comparison constant, so a branch whose metrics have the better comparison `Λ`
keeps all rows. On `D₀` both graph metrics have comparison `2 ≤ Λ_g = 2e²`. Hence the graph labels
form the transported graphs of the buffer at `Λ_g`, with the rows of the sharp input at `K₀ ≥ K_sh`
and the ray sum at every size `h ≥ C_br η`. The initial lapse is positive, tends to one and
satisfies the maximal lapse equation in the metric of the cap.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.Bootstrap (Branch Straight)
open Optical.InitialCap (GraphRecord InitialLapse)
open Optical.NormalData (plus minus)
open PrefixData
open Strategy.NormalGraph (prefixConstant)
open Strategy.Provisional

/-! ### A better comparison constant -/

section Branch
variable {K Λ s : ℝ} {σ : Sign} {w₀ : Sphere}

/-- The same branch with a smaller comparison constant. -/
def tighten (B : Branch K s σ w₀) (one : 1 ≤ Λ)
    (metric : ∀ t ∈ Icc 0 s, ∀ u v : Space,
      Λ⁻¹ * ‖v‖^2 ≤ B.d.ambient.h t u v v ∧ B.d.ambient.h t u v v ≤ Λ * ‖v‖^2)
    (straight : ∀ t ∈ Icc 0 s, Straight Λ (B.d.ambient.h t) (fun y => B.x (t,y))) :
    Branch Λ s σ w₀ where
  time := B.time
  one := one
  d := B.d
  full := B.full
  o := B.o
  x := B.x
  smooth := B.smooth
  diffeo := B.diffeo
  phase := B.phase
  velocity := B.velocity
  axes := B.axes
  graph := B.graph
  metric := metric
  straight := straight
  lapse := B.lapse

variable {z K₁ K₂ r r' η : ℝ}

/-- The rows of a graph do not depend on the comparison constant, and all bounds can be
increased. -/
theorem bounds_enlarge {B : Branch Λ s σ w₀} (h : Λ ≤ K) (H : (B.enlarge h).GraphBounds z K₁ r η)
    (hK : K₁ ≤ K₂) (hη : 0 ≤ η) (hr : r ≤ r') : B.GraphBounds z K₂ r' η := by
  have hm : ENNReal.ofReal (K₁*η) ≤ ENNReal.ofReal (K₂*η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hη)
  have hC := H.continuous
  refine ⟨H.oriented,⟨hC.alpha,hC.beta,hC.rho,hC.sigma,hC.betaBar⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (B.enlarge_energy h z _).symm.trans_le (H.chi.trans hm)
  · exact (B.enlarge_energy h z _).symm.trans_le (H.zeta.trans hm)
  · exact (B.enlarge_energy h z _).symm.trans_le (H.kappa.trans hm)
  · exact (B.enlarge_energy h z _).symm.trans_le (H.kappaBar.trans hm)
  · exact (B.enlarge_energy h z _).symm.trans_le (H.defect.trans hm)
  · exact (B.enlarge_energy h z _).symm.trans_le (H.kP.trans hm)
  · have h₁ := H.strong_chi
    rw [Branch.enlarge_length] at h₁
    exact h₁.trans hm
  · have h₁ := H.strong_zeta
    rw [Branch.enlarge_length] at h₁
    exact h₁.trans hm
  · exact (B.enlarge_flux h z).symm.trans_le (H.flux.trans hm)
  · exact (B.enlarge_lapse h z).symm.trans_le (H.lapse.trans hm)
  · exact (B.enlarge_rays h z).symm.trans_le (H.rays.trans (ENNReal.ofReal_le_ofReal hr))

end Branch

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Datum
variable {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε}
    {D : Domain C X}

theorem two_le_ratio (C : DomainChoices p) : 2 ≤ C.buffer.par.Λ := by
  rw [ratio_eq,C.par_normal.2.2]
  linarith [Real.one_le_exp (zero_le_two (α := ℝ))]

variable {CA Kf : ℝ} {k : RecordConstants} (E : OpticalEstimates C CA k Kf X D)
include E

/-- The graph labels at one sign and angle as a branch with the comparison `Λ_g`. -/
def graphBranch (σ : Sign) (θ : Sphere) : Branch C.buffer.par.Λ X.S σ θ :=
  tighten (D.labels.toPrefixLabels.branch E.inputs.comparison σ θ) (uniform D).one
    (fun t ht u v => (uniform D).comparison t ht u v) fun t ht y w => by
      have h := (E.comparison σ θ).1 t ht y w
      have h₀ : 0 ≤ w.1^2 + ‖w.2‖^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ two_pos (two_le_ratio C)) h₀).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right (two_le_ratio C) h₀)⟩

/-- The rows of the graph labels at `K₀ ≥ K_sh` and at every ray size `h ≥ C_br η`. -/
theorem graphBranch_bounds (hf : 1 ≤ Kf) {K₀ h : ℝ} (hK : sharpInput k Kf ≤ K₀)
    (hh : C.Cbr * X.record.q.η ≤ h) (σ : Sign) (θ : Sphere) (z : ℝ) :
    (graphBranch E σ θ).GraphBounds z K₀ h X.record.q.η :=
  bounds_enlarge (K := max k.chart (prefixConstant 1)) ((ratio_eq C).trans_le (le_max_right _ _))
    (E.inputs.graph_bounds hf σ θ z) hK sizes_eta.1 hh

/-- The phases of the branches are the signed phases of the datum. -/
theorem graphBranch_phase (σ : Sign) (θ : Sphere) (t : ℝ) (x : Space) :
    (graphBranch E σ θ).u (t,x) = X.T.u σ (t,x,θ) := by
  change σ.val * - -(σ.val * X.T.u σ (t,x,θ)) = _
  rcases σ.property with h | h <;> rw [h] <;> ring

/-- **The transported graphs** over the buffer slab of `u_-` with the partner `u_+`. -/
def graphRecord (hf : 1 ≤ Kf) {K₀ h : ℝ} (hK : sharpInput k Kf ≤ K₀)
    (hh : C.Cbr * X.record.q.η ≤ h) :
    GraphRecord ((uniform D).buffer minus) (X.T.u plus) K₀ h X.record.q.η where
  branch := graphBranch E
  lapse _ _ _ _ _ := rfl
  metric _ _ _ _ := rfl
  orientation _ _ _ _ _ _ := rfl
  increasing w t _ x := (graphBranch_phase E minus w t x).trans (buffer_phase _ (t,x,w)).symm
  decreasing w t _ x := graphBranch_phase E plus w t x
  axes w i := by
    have h := E.bases.2 (-w) i
    rw [neg_neg] at h
    exact h
  bounds := graphBranch_bounds E hf hK hh

omit E in
/-- The initial lapse on the metric of the cap is positive, tends to one and solves
`Δ_{g(0)}n₀ = |k(0)|²n₀`. -/
theorem initial_lapse (D : Domain C X) :
    InitialLapse X.record.datum.input fun x => X.T.slab.n (0,x) :=
  (capEvolution minus D.provisional.inputs.capValues
    (D.provisional.inputs.limit 0 (zero_time X.T))).lapse

end Datum
end Curvature.Aggregation.PrefixAngular
