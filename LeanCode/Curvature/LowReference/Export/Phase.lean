import Curvature.LowReference.Export.Labels
import Curvature.LowReference.Export.Slab

/-!
# The phases of an export

For definition `st:fd180-6:export`: `v_σ^q = qσ u_σ`. In the exported clock
`T^q v_σ^q = -|∇v_σ^q|` for both signs, the leaf gradient has the length `|∇u_σ|`, and the chart of
the leaf at `τ` is the one of `u_σ` at `qτ` multiplied by `qσ`. So the two functions are phases of
the unit reference slab. Their faces carry the measure `n dτ dA` of the exported clock.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open Export
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.NormalData (minus plus)
open Registration (UnitPhase)
open Registration.UnitTime (domain sign zero)
open Strategy (Sign)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

theorem factor_square (b : Bool) (σ : Sign) : sign b * σ.val * (sign b * σ.val) = 1 := by
  rw [mul_mul_mul_comm,sign_square,one_mul]
  rcases σ.property with h | h <;> rw [h] <;> norm_num

theorem scaled_pair {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : V →L[ℝ] ℝ) (r s : ℝ) (v : V) : (r • L) (s • v) = r * (s * L v) := by
  rw [smul_apply,map_smul,smul_eq_mul,smul_eq_mul]

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} (R : SelectedProduct.{u} N D 1) (b : Bool)
    (σ : Sign)

/-- The function `v_σ^q = qσ u_σ` on the spacetime. -/
def exportPhase (θ : Sphere) (q : R.M) : ℝ := sign b * σ.val * R.spacePhases.u σ (q,θ)

theorem exportPhase_smooth :
    SmoothScalar ((𝓡 2).prod A₄) (Function.uncurry (R.exportPhase b σ)) :=
  (SmoothScalar.constant _).mul (smooth_swap (R.spacePhases.smooth σ))

variable (θ : Sphere)

/-- The spatial gradients of `u_σ` and `v_σ^q` have the same length. -/
theorem exportPhase_slope (q : R.M) :
    Coarea.slope A₄ R.g (R.signedClock b) (R.exportPhase b σ θ) q =
      Coarea.slope A₄ R.g R.t (fun q => R.spacePhases.u σ (q,θ)) q := by
  have hu := (R.spacePhases.signed σ θ).smooth_u.mdifferentiable q
  have h₁ : |sign b * σ.val| = 1 :=
    abs_eq_abs.mpr (mul_self_eq_one_iff.mp (factor_square b σ)) |>.trans abs_one
  refine (changed_slope (R.toExport b) R.forward_maximal.space.slab.clock q).trans
    ((Coarea.slope_scale _ hu).trans ?_)
  rw [h₁,one_mul]
  rfl

/-- `T^q v_σ^q = -|∇u_σ|`. -/
theorem exportPhase_normal (q : R.M) :
    mvfderiv A₄ (R.exportPhase b σ θ) q (normal A₄ R.g (R.signedClock b) q) =
      -Coarea.slope A₄ R.g R.t (fun q => R.spacePhases.u σ (q,θ)) q := by
  have hu := (R.spacePhases.signed σ θ).smooth_u.mdifferentiable q
  have h : mvfderiv A₄ (fun q => R.spacePhases.u σ (q,θ)) q (normal A₄ R.g R.t q) =
      -σ.val * Coarea.slope A₄ R.g R.t (fun q => R.spacePhases.u σ (q,θ)) q :=
    R.spacePhases.equation σ θ q
  have hs : σ.val * σ.val = 1 := by
    rcases σ.property with h | h <;> rw [h] <;> norm_num
  have hn : normal A₄ R.g (R.signedClock b) q = sign b • normal A₄ R.g R.t q :=
    (R.toExport b).normal_eq R.forward_maximal.space.slab.clock q
  have hd : mvfderiv A₄ (R.exportPhase b σ θ) q =
      (sign b * σ.val) • mvfderiv A₄ (fun q => R.spacePhases.u σ (q,θ)) q :=
    Coarea.mvfderiv_scale _ hu
  refine (DFunLike.congr hd hn).trans ((scaled_pair _ _ _ _).trans ?_)
  refine (congrArg (fun r => sign b * σ.val * (sign b * r)) h).trans ?_
  linear_combination (-Coarea.slope A₄ R.g R.t (fun q => R.spacePhases.u σ (q,θ)) q) *
    (σ.val * σ.val * sign_square b + hs)

/-- The chart `v ω + ∇̸v` of `v = v_σ^q` on the leaf at `τ = s` in the labels x. -/
theorem exists_exportChart (s : domain b) : ∃ e : X ≃ₘ^∞⟮S₃,S₃⟯ X, ∀ x,
    e x = R.exportPhase b σ θ (R.F (sign b * s.val,x)) • (θ : X) +
      Registration.angularGradient (fun ν => R.exportPhase b σ ν (R.F (sign b * s.val,x))) θ := by
  have hs : sign b * s.val ∈ Icc (0:ℝ) 1 := (domain_iff b s.val).mp s.property
  have h₀ : sign b * σ.val ≠ 0 := left_ne_zero_of_mul_eq_one (factor_square b σ)
  obtain ⟨C,hC⟩ := R.comparison
  obtain ⟨e,he⟩ := hC.diffeomorphic σ _ hs θ
  let L : X ≃L[ℝ] X := ContinuousLinearEquiv.smulLeft (Units.mk0 _ h₀)
  let B := ((Optical.NormalizedPhase.raiseLabel θ).trans (planeLabel θ)).toContinuousLinearEquiv
  refine ⟨(e.trans B.toDiffeomorph).trans L.toDiffeomorph,fun x => ?_⟩
  have hv (ν : Sphere) : R.exportPhase b σ ν (R.F (sign b * s.val,x)) =
      sign b * σ.val * R.phases.u σ (sign b * s.val,x,ν) :=
    congrArg (sign b * σ.val * ·) (slabPhases_labels R.framed R.phases σ
      (z := (sign b * s.val,x)) ⟨hs,mem_univ _⟩ ν)
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (fun ν => R.phases.u σ (sign b * s.val,x,ν)) θ := by
    have h := (Coarea.scalar_contMDiff (R.spacePhases.smooth σ)).comp
      ((contMDiff_const (c := R.F (sign b * s.val,x))).prodMk (contMDiff_id (I := 𝓡 2)))
    refine (h.mdifferentiable (by simp) θ).congr_of_eventuallyEq (.of_forall fun ν => ?_)
    exact (slabPhases_labels R.framed R.phases σ (z := (sign b * s.val,x)) ⟨hs,mem_univ _⟩ ν).symm
  simp_rw [hv]
  refine Eq.trans ?_ (planeLabel_raise (fun ν => R.phases.u σ (sign b * s.val,x,ν)) _ hd)
  change (sign b * σ.val) • planeLabel θ (Optical.NormalizedPhase.raiseLabel θ (e x)) = _
  rw [he]
  rfl

/-- The phases `v_σ^q` of the export. -/
def exportedPhase : UnitPhase (R.exported b) where
  u := R.exportPhase b σ
  smooth_extension := R.exportPhase_smooth b σ
  regular θ q h := by
    have H := R.spacePhases.positive σ θ q
    have h' : Coarea.slope A₄ R.g (R.signedClock b) (R.exportPhase b σ θ) q = 0 := by
      have hz : Coarea.sliceGradient A₄ R.g (R.signedClock b) (R.exportPhase b σ θ) q = 0 := h
      rw [Coarea.slope,hz,map_zero,Real.sqrt_zero]
    exact H.ne' ((R.exportPhase_slope b σ θ q).symm.trans h')
  time θ q := by
    refine (R.exportPhase_normal b σ θ q).trans (congrArg Neg.neg ?_)
    rw [← R.exportPhase_slope b σ θ q]
    exact (inv_inv _).symm
  chart θ s :=
    letI := (R.toExport b).charts (t := R.t)
    letI := (R.toExport b).manifold (t := R.t)
    ((R.export_physical b).slice s).symm.trans (R.exists_exportChart b σ θ s).choose
  chart_eq θ s q := by
    letI := (R.toExport b).charts (t := R.t)
    letI := (R.toExport b).manifold (t := R.t)
    have hq : R.F (sign b * s.val,((R.export_physical b).slice s).symm q) = q.val :=
      congrArg Subtype.val (((R.export_physical b).slice s).apply_symm_apply q)
    exact ((R.exists_exportChart b σ θ s).choose_spec _).trans (congrArg (fun q : R.M =>
      R.exportPhase b σ θ q • (θ : X) +
        Registration.angularGradient (fun ν => R.exportPhase b σ ν q) θ) hq)

/-- The pair of phases, with `σ = 1` first. -/
def exportedPhases : Fin 2 → UnitPhase (R.exported b) :=
  ![R.exportedPhase b plus,R.exportedPhase b minus]

end SelectedProduct

end Curvature.LowReference.Selected
