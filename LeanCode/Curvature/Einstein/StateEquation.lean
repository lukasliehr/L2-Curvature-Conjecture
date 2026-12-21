import Curvature.Einstein.StateEquation.Rows
import Curvature.Einstein.Ricci.Open

/-!
# First-order evolution on the filled coefficient region

Part 5, `st:fd029-6:state-equation`. Starting with the geometric
reduced equation, recover both the symmetric and the solved system
on any open domain. The state uses the Euclidean entry norm and
the spatial derivative uses the square sum of the three state norms.
-/

open Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.StateEquation
open Sobolev (axis)
open Reduction (E State A₀ A decode toJet)

def state (g : X → Sym 4) (x : X) : State :=
  toJet.symm (jet g x)

def gradient (U : X → State) (x : X) : Gradient :=
  WithLp.toLp 2 fun j : Fin 3 => fderiv ℝ U x (axis j.succ)

theorem gradient_sq (U : X → State) (x : X) :
    ‖gradient U x‖^2 = ∑ j : Fin 3, ‖fderiv ℝ U x (axis j.succ)‖^2 :=
  Sobolev.gradient_norm_sq _

theorem state_jet (g : X → Sym 4) (x : X) : toJet (state g x) = jet g x :=
  toJet.apply_symm_apply _

theorem state_norm (g : X → Sym 4) (x : X) : ‖state g x‖ = jetNorm (jet g x) := by
  rw [← Reduction.norm_toJet, state_jet]

variable {Ω : Set X} {g : X → Sym 4} {U : X → State} {x : X} {Λ : ℝ}

theorem state_smooth (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (state g) Ω :=
  toJet.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr (jet_smooth ho hg))

private theorem second (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hu : ∀ y ∈ Ω, jet g y = toJet (U y)) (hx : x ∈ Ω) (i j : Fin 4) :
    decode (Reduction.row j (fderiv ℝ U x (axis i))) =
      fderiv ℝ (fun y => jet g y j) x (axis i) := by
  have he : EqOn U (state g) Ω := fun y hy =>
    toJet.injective ((hu y hy).symm.trans (state_jet g y).symm)
  have hd := (((state_smooth ho hg).congr he).contDiffAt (ho.mem_nhds hx)).differentiableAt
    (by simp)
  have hj : (fun y => jet g y j) =ᶠ[𝓝 x] decode ∘ Reduction.row j ∘ U := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [hu y hy]
    rfl
  rw [hj.fderiv_eq, (decode.hasFDerivAt.comp x
    ((Reduction.row j).hasFDerivAt.comp x hd.hasFDerivAt)).fderiv]
  rfl

theorem commute (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hu : ∀ y ∈ Ω, jet g y = toJet (U y)) (hx : x ∈ Ω) (j : Fin 3) :
    Reduction.row j.succ (fderiv ℝ U x (axis 0)) =
      Reduction.row 0 (fderiv ℝ U x (axis j.succ)) := by
  have h := hg.contDiffAt (ho.mem_nhds hx)
  have hd := (h.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp)
  have he (a b : Fin 4) :
      fderiv ℝ (fun y => jet g y b) x (axis a) =
        fderiv ℝ (fderiv ℝ g) x (axis a) (axis b) :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval hd.hasFDerivAt (axis b)).fderiv _
  apply decode.injective
  rw [second ho hg hu hx, second ho hg hu hx, he, he]
  exact h.isSymmSndFDerivAt (by
    simp
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) _ _

private theorem contraction (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hr : MapsTo g Ω regular) (hu : ∀ y ∈ Ω, jet g y = toJet (U y))
    (hx : x ∈ Ω) (he : reducedAt g x) :
    let z := entryEquiv 4 (g x)
    (∑ i, ∑ j, (decode z).val⁻¹ i j • Reduction.row j (fderiv ℝ U x (axis i))) =
      Reduction.source z (U x) := by
  intro z
  have hd (w : Sym 4) : decode (entryEquiv 4 w) = w := (entryEquiv 4).symm_apply_apply _
  apply decode.injective
  simp only [map_sum, map_smul, second ho hg hu hx, z, hd, Reduction.source, ← hu x hx]
  apply Subtype.ext
  ext i j
  let eval : Sym 4 →ₗ[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).comp
    (selfAdjoint.submodule ℝ (Mat 4)).subtype
  change eval (∑ a, ∑ b, (g x).val⁻¹ a b • fderiv ℝ (fun y => jet g y b) x (axis a)) =
    eval (reducedSource (g x) (jet g x))
  simp only [map_sum, map_smul, smul_eq_mul]
  exact (reducedAt_iff ho hg hr hx).mp he i j

/-- An already specified state is allowed, as in the uniform slab result.
Only the equation at the point of evaluation is needed. -/
theorem of_jet (hΛ : 1 ≤ Λ) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hk : MapsTo g Ω (Filled.K Λ)) (hu : ∀ y ∈ Ω, jet g y = toJet (U y))
    (hx : x ∈ Ω) (he : reducedAt g x) :
    let z := entryEquiv 4 (g x)
    let V := fderiv ℝ U x (axis 0)
    A₀ z V + (∑ j, A z j (gradient U x j)) = T z (U x) (U x) ∧
    V = P z (gradient U x) + Q z (U x) (U x) ∧
    ‖V‖ ≤ C₁ Λ * (‖gradient U x‖ + ‖U x‖^2) := by
  intro z V
  have hz : decode z ∈ Filled.K Λ := by
    rw [show decode z = g x from (entryEquiv 4).symm_apply_apply _]
    exact hk hx
  have hd : z ∈ Reduction.domain := (Filled.region hΛ).subset hz
  have hr : MapsTo g Ω regular :=
    fun _ hy => admissible_regular ((Filled.region hΛ).subset (hk hy))
  have hs : A₀ z V + (∑ j, A z j (gradient U x j)) = T z (U x) (U x) :=
    rows (D := fun i => fderiv ℝ U x (axis i)) hd (contraction ho hg hr hu hx he)
      (commute ho hg hu hx)
  have hv := solved (Y := gradient U x) hd hs
  exact ⟨hs, hv, (congrArg norm hv).le.trans (estimate hΛ hz _ _)⟩

theorem state_equation (hΛ : 1 ≤ Λ) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hk : MapsTo g Ω (Filled.K Λ)) (he : ∀ x ∈ Ω, reducedAt g x) (hx : x ∈ Ω) :
    let z := entryEquiv 4 (g x)
    let U := state g
    let V := fderiv ℝ U x (axis 0)
    A₀ z V + (∑ j, A z j (gradient U x j)) = T z (U x) (U x) ∧
    V = P z (gradient U x) + Q z (U x) (U x) ∧
    ‖V‖ ≤ C₁ Λ * (‖gradient U x‖ + ‖U x‖^2) :=
  of_jet hΛ ho hg hk (fun y _ => (state_jet g y).symm) hx (he x hx)

end Curvature.Einstein.StateEquation
