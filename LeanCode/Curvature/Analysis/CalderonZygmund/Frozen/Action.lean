import Curvature.Analysis.CalderonZygmund.Frozen.Operator
import Curvature.Analysis.CalderonZygmund.Frozen.Symbol

/-!
# Common representatives of the frozen Hessian

For `st:cz-b:frozen` and `st:cz-b:cutoff-step`, a square-integrable
input uses the same representative in both estimates. No integrability
beyond L² is required for the Fourier identities.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

def asTwo (f : X → ℂ) : L2 := by
  classical
  exact if hf : MemLp f 2 volume then hf.toLp _ else 0

def hat (f : X → ℂ) : L2 := 𝓕 (asTwo f)

theorem asTwo_eq {f : X → ℂ} (hf : MemLp f 2 volume) : asTwo f = hf.toLp _ := by
  simp [asTwo,hf]

theorem asTwo_ae {f : X → ℂ} (hf : MemLp f 2 volume) : ⇑(asTwo f) =ᵐ[volume] f := by
  rw [asTwo_eq hf]
  exact hf.coeFn_toLp

theorem asTwo_eq_of_ae {f : X → ℂ} (hf : MemLp f 2 volume) {u : L2}
    (hu : ⇑u =ᵐ[volume] f) : asTwo f = u :=
  Lp.ext ((asTwo_ae hf).trans hu.symm)

theorem eq_of_hat {f g : X → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (he : ⇑(hat f) =ᵐ[volume] hat g) : f =ᵐ[volume] g := by
  have hh : asTwo f = asTwo g := (Lp.fourierTransformₗᵢ X ℂ).injective (Lp.ext he)
  exact (asTwo_ae hf).symm.trans (hh.symm ▸ asTwo_ae hg)

namespace Data

variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

def action (f : X → ℂ) := h.array T (asTwo f)

theorem action_congr {f g : X → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (he : f =ᵐ[volume] g) : h.action f = h.action g := by
  rw [action,action,asTwo_eq_of_ae hf ((asTwo_ae hg).trans he.symm)]

theorem action_two (f : X → ℂ) (hf : MemLp f 2 volume) :
    MemLp (h.action f) 2 volume ∧
    eLpNorm (h.action f) 2 volume ≤ ENNReal.ofReal lam⁻¹ * eLpNorm f 2 volume := by
  rw [action,asTwo_eq hf,← Lp.enorm_toLp hf]
  exact ⟨h.array_mem _ _,h.bound_two _⟩

theorem action_p {p : ℝ} (hp : 1 < p) (f : X → ℂ) (hf : MemLp f 2 volume)
    (hf' : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (h.action f) (ENNReal.ofReal p) volume ∧
    eLpNorm (h.action f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Localization.constant p lam Λ) * eLpNorm f (ENNReal.ofReal p) volume := by
  letI := fact_one hp
  have he : h.array (Tlp hp) (hf'.toLp _) =ᵐ[volume] h.action f :=
    h.compatible hp (hf'.coeFn_toLp.trans (asTwo_ae hf).symm)
  exact ⟨(h.array_mem _ _).ae_eq he,
    (eLpNorm_congr_ae he.symm).trans_le ((h.bound hp _).trans_eq (by rw [Lp.enorm_toLp]))⟩

theorem action_sub (f g : X → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    h.action (f-g) =ᵐ[volume] h.action f - h.action g := by
  have he : asTwo (f-g) = asTwo f - asTwo g :=
    asTwo_eq_of_ae (hf.sub hg) ((Lp.coeFn_sub _ _).trans ((asTwo_ae hf).sub (asTwo_ae hg)))
  rw [action,action,action,he]
  refine (h.two_ae _).symm.trans ?_
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans ((h.two_ae _).sub (h.two_ae _))

theorem action_add {f g : X → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    h.action (f+g) =ᵐ[volume] h.action f + h.action g := by
  have he : asTwo (f+g) = asTwo f + asTwo g :=
    asTwo_eq_of_ae (hf.add hg) ((Lp.coeFn_add _ _).trans ((asTwo_ae hf).add (asTwo_ae hg)))
  rw [action,action,action,he]
  refine (h.two_ae _).symm.trans ?_
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans ((h.two_ae _).add (h.two_ae _))

theorem action_zero : h.action 0 =ᵐ[volume] 0 := by
  have hz : MemLp (0 : X → ℂ) 2 volume := MemLp.zero
  simpa only [sub_self] using h.action_sub _ _ hz hz

theorem hat_action (i j : Fin 3) (f : X → ℂ) :
    (hat (fun x => h.action f x (i,j)) : X → ℂ) =ᵐ[volume]
      fun ξ => (symbol A i j ξ : ℂ) * hat f ξ := by
  have he : asTwo (fun x => h.action f x (i,j)) = h.components T i j (asTwo f) :=
    asTwo_eq_of_ae (Lp.memLp _) EventuallyEq.rfl
  rw [hat,he]
  exact h.fourier i j (asTwo f)

end Data
end Curvature.Elliptic.CZ.Frozen
