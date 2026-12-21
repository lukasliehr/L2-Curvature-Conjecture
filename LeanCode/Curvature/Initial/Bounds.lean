import Curvature.Initial.Bounds.Area
import Curvature.Initial.Bounds.Signed
import Curvature.Initial.Bounds.Integral

/-!
# Prepared initial operators

Definition 66.1, `st:initial-bounds:setting`, including the bounded
metric amplitude at either sign. The annular restrictions agree
pointwise with the branches of Definition 67.1. Graph data of
Definition 66.4, `st:fd089-2:graphs`, use the same level geometry.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.Bounds.Prepared
open Angular (Sphere)
open Inversion (X Seed Sign p c)
open Parabolic.Graph (Field)

variable {ε R₀ : ℝ} {g : Field} {u : Seed} (d : Prepared ε R₀ g u) (σ : Sign)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]

include d in
theorem amplitude : Bounded (fun z => (c g u σ z : ℂ)) := by
  have hc := (Inversion.amplitude_smooth d.data d.data.background σ).continuous
  have hk : IsCompact (Metric.closedBall (0:X) R₀ ×ˢ (univ : Set Sphere)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable,max 1 B,zero_le_one.trans (le_max_left _ _),?_⟩
  rintro ⟨x,w⟩
  by_cases hx : ‖x‖ ≤ R₀
  · exact (hB (x,w) ⟨mem_closedBall_zero_iff.mpr hx,trivial⟩).trans (le_max_right _ _)
  rw [d.c_exterior σ w (lt_of_not_ge hx).le,Complex.ofReal_one,norm_one]
  exact le_max_left _ _

def T {b : X × Sphere → E} (hb : Bounded b) : D →ₗ[ℂ] (X → E) :=
  operator (d.signed σ).smooth.continuous.measurable hb

def M : D →ₗ[ℂ] (X → ℂ) :=
  d.T σ (b := fun _ => (1:ℂ)) ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩

def Q : D →ₗ[ℂ] (X → ℂ) := d.T σ (d.amplitude σ)

theorem T_value {b : X × Sphere → E} (hb : Bounded b) (h : D)
    {f : X → ℂ} (hf : f =ᵐ[volume] h.val) :
    (∀ x, Integrable (kernel (p u σ) b f x) volume) ∧ integral (p u σ) b f = d.T σ hb h ∧
      Measurable (d.T σ hb h) := by
  have hv := (d.signed σ).smooth.continuous.measurable
  have hrep := representative hv hb h hf
  exact ⟨hrep.1,hrep.2,borel hv hb (Lp.stronglyMeasurable h.val).measurable⟩

theorem M_exterior (h : D) {x : X} (hx : R₀ ≤ ‖x‖) :
    d.M σ h x = Fourier.Normalization.representative 1 (⇑h.val) x :=
  inverse h (Inversion.p_exterior d.data σ hx)

theorem M_annular {g' : Field} (a : Inversion.Data g' g u R₀) (h : Inversion.Dstar) :
    d.M σ (annular h) = Inversion.M a σ h :=
  scalar (p u σ) (fun _ => 1) h.val

theorem Q_annular {g' : Field} (a : Inversion.Data g' g u R₀) (h : Inversion.Dstar) :
    d.Q σ (annular h) = Inversion.Qbar a σ h :=
  scalar (p u σ) (fun z => (c g u σ z : ℂ)) h.val

end Curvature.Initial.Bounds.Prepared
