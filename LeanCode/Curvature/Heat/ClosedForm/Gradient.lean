import Curvature.Heat.ClosedForm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.UniformSpace.AbstractCompletion

/-!
# The completion of tests in the gradient norm

The Hilbert space construction in `st:heat-a:plane`(5) and
`st:heat-a:form-domain`(3)–(4) also applies to the gradient forms
of `st:fm039-1:closed-gradient-form`. The two Hilbert spaces represent
sections and one-form valued sections. Density of the adjoint tests
ensures uniqueness of a limiting gradient at a given section.
-/

open Filter Set
open scoped InnerProductSpace Topology

noncomputable section

namespace Curvature.Heat

/-- Value and derivative classes of compact smooth sections. -/
structure TestGraph (ι H G : Type*) [AddCommGroup ι] [Module ℂ ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  val : ι →ₗ[ℂ] H
  grad : ι →ₗ[ℂ] G

namespace TestGraph

variable {ι H G : Type*} [AddCommGroup ι] [Module ℂ ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] (T : TestGraph ι H G)

def pair : ι →ₗ[ℂ] WithLp 2 (H × G) :=
  (WithLp.linearEquiv 2 ℂ (H × G)).symm.toLinearMap.comp (T.val.prod T.grad)

/-- Both components are closed simultaneously in the Hilbert sum. -/
def Domain : Submodule ℂ (WithLp 2 (H × G)) := T.pair.range.topologicalClosure

def lift : ι →ₗ[ℂ] T.Domain :=
  T.pair.codRestrict T.Domain fun t => subset_closure (Set.mem_range_self t)

def iota : T.Domain →L[ℂ] H := (WithLp.fstL 2 ℂ H G).comp T.Domain.subtypeL

def gradient : T.Domain →L[ℂ] G := (WithLp.sndL 2 ℂ H G).comp T.Domain.subtypeL

@[simp] theorem iota_lift (t : ι) : T.iota (T.lift t) = T.val t := rfl

@[simp] theorem gradient_lift (t : ι) : T.gradient (T.lift t) = T.grad t := rfl

theorem lift_injective (hv : Function.Injective T.val) : Function.Injective T.lift :=
  fun _ _ h => hv (congrArg T.iota h)

theorem ext {u v : T.Domain} (hv : T.iota u = T.iota v)
    (hg : T.gradient u = T.gradient v) : u = v :=
  Subtype.ext ((WithLp.equiv 2 (H × G)).injective (Prod.ext hv hg))

theorem norm_sq (u : T.Domain) :
    ‖u‖ ^ 2 = ‖T.iota u‖ ^ 2 + ‖T.gradient u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

theorem norm_sq_lift (t : ι) : ‖T.lift t‖ ^ 2 = ‖T.val t‖ ^ 2 + ‖T.grad t‖ ^ 2 :=
  T.norm_sq (T.lift t)

theorem norm_iota_le (u : T.Domain) : ‖T.iota u‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le H u.val

theorem norm_gradient_le (u : T.Domain) : ‖T.gradient u‖ ≤ ‖u‖ :=
  WithLp.norm_snd_le H u.val

theorem approximate (u : T.Domain) : ∃ t : ℕ → ι, Tendsto (T.lift ∘ t) atTop (𝓝 u) := by
  have hu : u.val ∈ closure (Set.range T.pair) := u.property
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hu
  choose t he using hf
  refine ⟨t,tendsto_subtype_rng.mpr ?_⟩
  rw [← funext he] at ht
  exact ht

theorem test_dense : DenseRange T.lift := by
  intro u
  obtain ⟨t,ht⟩ := T.approximate u
  exact mem_closure_of_tendsto ht (.of_forall fun n => ⟨t n,rfl⟩)

theorem iota_dense (hd : DenseRange T.val) : DenseRange T.iota := by
  intro x
  exact closure_mono (show Set.range T.val ⊆ Set.range T.iota from by
    rintro _ ⟨t,rfl⟩
    exact ⟨T.lift t,rfl⟩) (hd x)

/-- A single sequence realizes both limits. -/
theorem mem_iff_limit (x : H) (y : G) :
    (∃ u : T.Domain, T.iota u = x ∧ T.gradient u = y) ↔
      ∃ t : ℕ → ι, Tendsto (fun n => T.val (t n)) atTop (𝓝 x) ∧
        Tendsto (fun n => T.grad (t n)) atTop (𝓝 y) := by
  constructor
  · rintro ⟨u,rfl,rfl⟩
    obtain ⟨t,ht⟩ := T.approximate u
    exact ⟨t,(T.iota.continuous.tendsto u).comp ht,(T.gradient.continuous.tendsto u).comp ht⟩
  · rintro ⟨t,hx,hy⟩
    have ht : Tendsto (T.pair ∘ t) atTop (𝓝 (WithLp.toLp 2 (x,y))) :=
      ((WithLp.prod_continuous_toLp 2 H G).tendsto (x,y)).comp (hx.prodMk_nhds hy)
    have h : WithLp.toLp 2 (x,y) ∈ closure (Set.range T.pair) :=
      mem_closure_of_tendsto ht (.of_forall fun n => ⟨t n,rfl⟩)
    exact ⟨⟨_,h⟩,rfl,rfl⟩

/-- When values separate tests, the image of the lift is the original
linear test space with its exact graph norm. -/
def coreEquiv (hv : Function.Injective T.val) : ι ≃ₗ[ℂ] T.lift.range :=
  LinearEquiv.ofInjective _ (T.lift_injective hv)

def q (u v : T.Domain) : ℂ := ⟪T.gradient v,T.gradient u⟫_ℂ

theorem q_lift (s t : ι) : T.q (T.lift s) (T.lift t) = ⟪T.grad t,T.grad s⟫_ℂ := rfl

theorem inner_eq_add (u v : T.Domain) :
    ⟪v,u⟫_ℂ = ⟪T.iota v,T.iota u⟫_ℂ + T.q u v := rfl

theorem norm_q_le (u v : T.Domain) : ‖T.q u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (T.norm_gradient_le v) (T.norm_gradient_le u) (norm_nonneg _) (norm_nonneg _))

theorem continuous_q : Continuous (Function.uncurry T.q) := by
  unfold Function.uncurry q
  fun_prop

theorem q_unique (f : T.Domain → T.Domain → ℂ) (hf : Continuous (Function.uncurry f))
    (h : ∀ s t, f (T.lift s) (T.lift t) = ⟪T.grad t,T.grad s⟫_ℂ) : f = T.q := by
  have he := (T.test_dense.prodMap T.test_dense).equalizer hf T.continuous_q
    (funext fun p => h p.1 p.2)
  exact funext fun u => funext fun v => congrFun he (u,v)

/-- Integration by parts with a fixed test extends to the whole graph. -/
theorem adjoint_identity (Z : G) (d : H)
    (h : ∀ t, ⟪Z,T.grad t⟫_ℂ = ⟪d,T.val t⟫_ℂ) (u : T.Domain) :
    ⟪Z,T.gradient u⟫_ℂ = ⟪d,T.iota u⟫_ℂ := by
  have he : (fun v => ⟪Z,T.gradient v⟫_ℂ) = (fun v => ⟪d,T.iota v⟫_ℂ) :=
    T.test_dense.equalizer (by fun_prop) (by fun_prop) (funext h)
  exact congrFun he u

theorem iota_injective {κ : Type*} (Z : κ → G) (d : κ → H) (hd : DenseRange Z)
    (h : ∀ t k, ⟪Z k,T.grad t⟫_ℂ = ⟪d k,T.val t⟫_ℂ) : Function.Injective T.iota := by
  intro u v huv
  apply T.ext huv
  apply hd.eq_of_inner_right ℂ
  intro k
  rw [T.adjoint_identity _ _ (fun t => h t k), T.adjoint_identity _ _ (fun t => h t k), huv]

variable [CompleteSpace H] [CompleteSpace G]

instance : CompleteSpace T.Domain := by
  unfold Domain
  infer_instance

/-- The completion uses the actual test image and its inherited inner
product. The completion map is the linear isometry of that subspace. -/
def completion : AbstractCompletion T.lift.range where
  space := T.Domain
  coe := T.lift.range.subtypeₗᵢ
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := T.lift.range.subtypeₗᵢ.isometry.isUniformInducing
  dense := by
    intro u
    exact closure_mono (show Set.range T.lift ⊆ Set.range T.lift.range.subtypeₗᵢ from by
      rintro _ ⟨t,rfl⟩
      exact ⟨T.lift.rangeRestrict t,rfl⟩) (T.test_dense u)

def form (hd : DenseRange T.val) (hi : Function.Injective T.iota) :
    ClosedForm H T.Domain :=
  ClosedForm.ofGradient T.iota T.gradient hi (T.iota_dense hd) T.inner_eq_add

@[simp] theorem form_iota (hd : DenseRange T.val) (hi : Function.Injective T.iota) :
    (T.form hd hi).iota = T.iota := rfl

@[simp] theorem form_q (hd : DenseRange T.val) (hi : Function.Injective T.iota) :
    (T.form hd hi).q = T.q :=
  funext fun u => funext fun v =>
    ClosedForm.ofGradient_q T.iota T.gradient hi (T.iota_dense hd) T.inner_eq_add u v

end TestGraph
end Curvature.Heat
