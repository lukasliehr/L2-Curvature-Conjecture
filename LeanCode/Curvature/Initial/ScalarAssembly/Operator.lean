import Curvature.Initial.ScalarAssembly.Polar
import Curvature.Initial.ScalarAssembly.Phase
import Curvature.Initial.Bounds

/-!
# The scalar assembly operator and its amplitudes

Definition 63.3, `st:scalar-assembly:setting` (N3),(N4). The signed
operators are linear on the full frequency-ball subspace. The
bound is uniform in the spatial point. Continuity requires only
spatial continuity in each direction and the common Borel bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded kernel)
open Inversion (Seed Sign p)
open Differentiate (unit normalization)
open Parabolic.Graph (Field)

structure Symbol where
  value : Space × Sphere → ℂ
  borel : Measurable value
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ z, ‖value z‖ ≤ C

theorem Symbol.bounded (b : Symbol) : Bounded b.value :=
  ⟨b.borel,b.C,b.nonneg,b.bound⟩

def Symbol.one : Symbol := ⟨fun _ => 1,measurable_const,1,zero_le_one,fun _ => norm_one.le⟩

def Symbol.real (b : Space × Sphere → ℝ) (hm : Measurable b)
    (C : ℝ) (hc : 0 ≤ C) (h : ∀ z, |b z| ≤ C) : Symbol :=
  ⟨fun z => (b z : ℂ),Complex.measurable_ofReal.comp hm,C,hc,
    fun z => by rw [Complex.norm_real,Real.norm_eq_abs]; exact h z⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]
    {v : Seed} {b : Space × Sphere → E}

def amplitudeSup (b : Space × Sphere → E) := ⨆ z, ‖b z‖

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [BorelSpace E] in
theorem amplitude_bound (hb : Bounded b) (z : Space × Sphere) : ‖b z‖ ≤ amplitudeSup b := by
  obtain ⟨C,_,hC⟩ := hb.bound
  exact le_ciSup (f := fun z => ‖b z‖) ⟨C,by rintro _ ⟨a,rfl⟩; exact hC a⟩ _

theorem normalization_pos : 0 < normalization := by unfold normalization; positivity

theorem operator_bound (hv : Measurable v) (hb : Bounded b) (h : D) (x : Space) :
    ‖Bounds.operator hv hb h x‖ ≤ normalization * amplitudeSup b * ∫ ξ, ‖h.val ξ‖ := by
  have hn := (norm_nonneg _).trans (amplitude_bound hb (0,unit 0))
  have hi := Bounds.section_integrable hv hb h x
  change ‖normalization • ∫ ξ, kernel v b h.val x ξ‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg normalization_pos.le,mul_assoc,mul_comm (amplitudeSup b)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
    normalization_pos.le
  rw [← integral_mul_const]
  exact integral_mono hi.norm ((Bounds.integrable h).norm.mul_const _)
    (kernel_bound hn (amplitude_bound hb) v h.val x)

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_continuous (hv : Continuous v)
    (hc : ∀ w, Continuous (fun x => b (x,w))) (f : Space → ℂ) (ξ : Space) :
    Continuous (fun x => kernel v b f x ξ) := by
  by_cases hz : ξ = 0
  · simp only [kernel,if_pos hz]
    exact continuous_const
  simp only [kernel,if_neg hz]
  have hp := Complex.continuous_ofReal.comp (hv.comp
    (continuous_id.prodMk (continuous_const (y := unit ξ))))
  exact (((continuous_const.mul hp).cexp).mul continuous_const).smul (hc _)

theorem operator_continuous (hv : Continuous v) (hb : Bounded b)
    (hc : ∀ w, Continuous (fun x => b (x,w))) (h : D) :
    Continuous (Bounds.operator hv.measurable hb h) := by
  obtain ⟨C,hC,hb'⟩ := hb.bound
  exact (continuous_of_dominated (F := kernel v b h.val)
    (fun x => (Bounds.section_integrable hv.measurable hb h x).1)
    (fun x => .of_forall (kernel_bound hC hb' v h.val x))
    ((Bounds.integrable h).norm.mul_const C) (.of_forall (kernel_continuous hv hc h.val))).const_smul
      normalization

namespace Phase
variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)

def T (hb : Bounded b) : D →ₗ[ℂ] (Space → E) :=
  Bounds.operator (a.signed σ).smooth.continuous.measurable hb

def M : D →ₗ[ℂ] (Space → ℂ) := a.T σ Symbol.one.bounded

theorem polar_value (hb : Bounded b) (h : D) {f : Space → ℂ} (hf : Measurable f)
    (he : f =ᵐ[volume] h.val) :
    a.T σ hb h = polar (p u σ) b f :=
  (polar_eq (a.signed σ).smooth.continuous.measurable hb hf h he).symm

theorem T_borel (hb : Bounded b) (h : D) :
    Measurable (a.T σ hb h) :=
  Bounds.borel (a.signed σ).smooth.continuous.measurable hb (Lp.stronglyMeasurable h.val).measurable

theorem T_bound (hb : Bounded b) (h : D) (x : Space) :
    ‖a.T σ hb h x‖ ≤ normalization * amplitudeSup b * ∫ ξ, ‖h.val ξ‖ :=
  operator_bound _ hb h x

theorem T_continuous (hb : Bounded b) (hc : ∀ w, Continuous (fun x => b (x,w))) (h : D) :
    Continuous (a.T σ hb h) :=
  operator_continuous (a.signed σ).smooth.continuous hb hc h

theorem M_continuous (h : D) : Continuous (a.M σ h) :=
  a.T_continuous σ Symbol.one.bounded (fun _ => continuous_const) h

theorem prepared_eq {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) (ha : A1 u R₀)
    (hb : Bounded b) : a.T σ hb = (a.prepared hε ha).T σ hb := rfl

end Phase
end Curvature.Initial.ScalarAssembly
