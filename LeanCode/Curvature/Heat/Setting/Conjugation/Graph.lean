import Curvature.Heat.Setting.Conjugation.Lift

/-!
# Real structure on the closed test graph

Conjugation of the values and of the derivatives preserves the
graph by simultaneous approximation. Projecting each approximant
onto the fixed subspace gives density of the real compact tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate Topology
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace TestGraph

variable {ι H G : Type*} [AddCommGroup ι] [Module ℂ ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

structure Reflection (T : TestGraph ι H G) where
  value : Conjugation H
  derivative : Conjugation G
  test : ι → ι
  val_eq : ∀ s, value.J (T.val s) = T.val (test s)
  grad_eq : ∀ s, derivative.J (T.grad s) = T.grad (test s)

namespace Reflection
variable {T : TestGraph ι H G} (A : T.Reflection)

private def reflect (u : T.Domain) : T.Domain := by
  refine ⟨WithLp.toLp 2 (A.value.J (T.iota u),A.derivative.J (T.gradient u)),?_⟩
  obtain ⟨s,hs⟩ := T.approximate u
  have ht := ((A.value.J.continuous.tendsto _).comp
    ((T.iota.continuous.tendsto _).comp hs)).prodMk_nhds
      ((A.derivative.J.continuous.tendsto _).comp ((T.gradient.continuous.tendsto _).comp hs))
  refine mem_closure_of_tendsto ((WithLp.prod_continuous_toLp 2 H G).continuousAt.tendsto.comp ht)
    (.of_forall fun i => ⟨A.test (s i),?_⟩)
  change WithLp.toLp 2 (T.val _,T.grad _) =
    WithLp.toLp 2 (A.value.J (T.val (s i)),A.derivative.J (T.grad (s i)))
  rw [A.val_eq,A.grad_eq]

def conjugation : Conjugation T.Domain where
  J := {
    toFun := A.reflect
    map_add' u v := by
      apply T.ext
      · change A.value.J (T.iota (u+v)) = T.iota (A.reflect u + A.reflect v)
        rw [map_add,map_add,map_add]
        rfl
      · change A.derivative.J (T.gradient (u+v)) = T.gradient (A.reflect u + A.reflect v)
        rw [map_add,map_add,map_add]
        rfl
    map_smul' a u := by
      apply T.ext
      · change A.value.J ((T.iota.restrictScalars ℝ) (a • u)) =
          (T.iota.restrictScalars ℝ) (a • A.reflect u)
        rw [map_smul,map_smul,map_smul]
        rfl
      · change A.derivative.J ((T.gradient.restrictScalars ℝ) (a • u)) =
          (T.gradient.restrictScalars ℝ) (a • A.reflect u)
        rw [map_smul,map_smul,map_smul]
        rfl
    norm_map' u := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [T.norm_sq,T.norm_sq]
      exact congrArg₂ (· + ·) (congrArg (· ^ 2) (A.value.J.norm_map _))
        (congrArg (· ^ 2) (A.derivative.J.norm_map _)) }
  involutive u := T.ext (A.value.involutive _) (A.derivative.involutive _)
  inner u v := by
    change ⟪A.value.J (T.iota u),A.value.J (T.iota v)⟫_ℂ +
        ⟪A.derivative.J (T.gradient u),A.derivative.J (T.gradient v)⟫_ℂ =
      conj (⟪T.iota u,T.iota v⟫_ℂ + ⟪T.gradient u,T.gradient v⟫_ℂ)
    rw [A.value.inner,A.derivative.inner,map_add]

theorem iota (u : T.Domain) : T.iota (A.conjugation.J u) = A.value.J (T.iota u) := rfl
theorem gradient (u : T.Domain) :
    T.gradient (A.conjugation.J u) = A.derivative.J (T.gradient u) := rfl

theorem lift (s : ι) : A.conjugation.J (T.lift s) = T.lift (A.test s) :=
  T.ext (A.val_eq _) (A.grad_eq _)

theorem real_lift (hi : Function.Injective T.val) (s : ι) :
    ∃ r : ι, A.test r = r ∧ T.lift r = A.conjugation.realPart (T.lift s) := by
  let r := ((↑(1/2:ℝ)):ℂ) • (s + A.test s)
  have he : T.lift r = A.conjugation.realPart (T.lift s) := by
    rw [Conjugation.realPart_apply,A.lift]
    unfold r
    rw [map_smul,map_add,Complex.coe_smul]
  refine ⟨r,T.lift_injective hi ?_,he⟩
  rw [← A.lift,he]
  exact A.conjugation.realPart_mem _

theorem real_dense (hi : Function.Injective T.val) (u : A.conjugation.fixed) :
    ∃ r : ℕ → ι, (∀ n, A.test (r n) = r n) ∧ Tendsto (T.lift ∘ r) atTop (𝓝 u.val) := by
  obtain ⟨s,hs⟩ := T.approximate u.val
  choose r hr he using fun n => A.real_lift hi (s n)
  refine ⟨r,hr,?_⟩
  have hh := (A.conjugation.realPart.continuous.tendsto u.val).comp hs
  rw [A.conjugation.realPart_fixed u.property] at hh
  exact hh.congr fun n => (he n).symm

theorem gradient_fixed (u : A.conjugation.fixed) :
    T.gradient u.val ∈ A.derivative.fixed :=
  (A.gradient u.val).symm.trans (congrArg T.gradient (A.conjugation.fixed_apply u))

def realGradient : A.conjugation.fixed →L[ℝ] A.derivative.fixed :=
  ((T.gradient.restrictScalars ℝ).comp A.conjugation.fixed.subtypeL).codRestrict
    A.derivative.fixed A.gradient_fixed

theorem realGradient_apply (u : A.conjugation.fixed) :
    (A.realGradient u).val = T.gradient u.val := rfl

theorem real_norm_sq (u : A.conjugation.fixed) :
    ‖u‖ ^ 2 = ‖T.iota u.val‖ ^ 2 + ‖A.realGradient u‖ ^ 2 := T.norm_sq u.val

variable [CompleteSpace H] [CompleteSpace G]

def closed (hd : DenseRange T.val) (hi : Function.Injective T.iota) :
    (T.form hd hi).Conjugation :=
  ⟨A.value,A.conjugation,fun _ => rfl⟩

end Reflection
end TestGraph
end Curvature.Heat
