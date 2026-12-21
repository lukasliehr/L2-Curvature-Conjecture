import Curvature.Terminal.Slots.OrderZero.Cases
import Curvature.DivCurl.Recovery.Insertion.Algebra

/-!
# Reading the universal weight-two expressions as tensors

Lemma `st:fd189-1:curvature-slots`. Only the proof of equality
uses a pointwise orthonormal basis. The expression itself uses the
metric inverse on every paired slot in any coordinates.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor Tensor.WeightedContractions
open Harmonic (X)
open DivCurl (Frame frame_nonempty)
open DivCurl.MaximalVacuum (slotEmbedding slot_arguments)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {h k : BilinearField S M} (hg : IsRiemannian S h)
    (hk : Coarea.RegularTensor S b₀ ∞ (ofFormField k)) {p : M}
    (b : Frame hg p)

def data : Inputs := coordinates b.val (atPoint hg hk p)

theorem data_metric (i j : Spatial) : Inputs.metric (data hg hk b) i j = delta i j := by
  letI := tangent_finite S p
  change components b.val 0 2 (ofFormField h p) (Fin.elim0,![i,j]) = _
  rw [components_eq_evaluate,ofFormField,ofBilinear_apply]
  exact b.property i j

theorem data_second (i j : Spatial) :
    Inputs.second (data hg hk b) i j = k p (b.val i) (b.val j) := by
  letI := tangent_finite S p
  change components b.val 0 2 (ofFormField k p) (Fin.elim0,![i,j]) = _
  rw [components_eq_evaluate,ofFormField,ofBilinear_apply]
  rfl

theorem data_derivative (i j l : Spatial) :
    Inputs.derivative (data hg hk b) i j l =
      components b.val 0 3 (covariantDerivative b₀ hg.toSmoothMetric (ofFormField k) p)
        (Fin.elim0,![i,j,l]) := by
  change components b.val 0 3 ((Factor.J 0).value hg hk p) (Fin.elim0,![i,j,l]) = _
  rw [Factor.J_zero]
  rfl

theorem data_ric : Inputs.ric (data hg hk b) = DivCurl.ricci hg b := by
  letI := tangent_finite S p
  ext i j
  change components b.val 0 2 (hg.ricciJetTensor 0 p) (Fin.elim0,![i,j]) =
    hg.ricciValue p (b.val i) (b.val j)
  rw [components_eq_evaluate,← covariant_apply,SmoothMetric.ricciJetTensor,
    LinearEquiv.apply_symm_apply]
  rw [show b.val ∘ ![i,j] = ![b.val i,b.val j] by funext l; fin_cases l <;> rfl]
  rfl

theorem data_curvature :
    DivCurl.curvature hg b = spatialModel (Inputs.ric (data hg hk b)) := by
  have he : PairSymm (DivCurl.curvature hg b) :=
    ⟨⟨fun _ _ _ _ => hg.four_swap_first _ _ _ _,fun _ _ _ _ => hg.four_swap_last _ _ _ _⟩,
      fun _ _ _ _ => hg.pair_symmetry _ _ _ _⟩
  rw [data_ric,(DivCurl.traces hg b).1]
  exact (three_dimensional he).2

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N] {g : BilinearField J N}
    (H : SmoothMetric J g) {x : N} (T : TangentSpace J x)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace J x)

def frame (i : Slot) := Fin.cons (α := fun _ => TangentSpace J x) T (L ∘ b.val) i

def ambient : Components := fun a c i j =>
  H.four x (frame hg b T L a) (frame hg b T L c) (frame hg b T L i) (frame hg b T L j)

omit [IsManifold S ∞ M] in
theorem ambient_symm : PairSymm (ambient hg b H T L) :=
  ⟨⟨fun _ _ _ _ => H.four_swap_first _ _ _ _,fun _ _ _ _ => H.four_swap_last _ _ _ _⟩,
    fun _ _ _ _ => H.pair_symmetry _ _ _ _⟩

theorem identify {τ : Finset (Fin 4)} {e : Expression (4 - τ.card) 2}
    (he : ∀ {A R}, Equations A R → ∀ u, value A e u = read R (slotEmbedding τ u))
    (hE : Equations (data hg hk b) (ambient hg b H T L)) :
    letI := tangent_finite S p
    letI := tangent_finite J x
    temporal τ T L (H.jetTensor 0 x) = e.value hg hk p := by
  letI := tangent_finite S p
  letI := tangent_finite J x
  apply (components b.val 0 _).injective
  funext ⟨i,u⟩
  rw [Subsingleton.elim i Fin.elim0,Expression.value,
    value_eq b.val _ (hg.flat p) (hg.symm p) (fun i j => b.property i j)]
  refine Eq.trans ?_ (he hE u).symm
  rw [temporal_components,slot_arguments,SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]
  let w := slotEmbedding τ u
  let a := frame hg b T L
  have hv : a ∘ w = ![a (w 0),a (w 1),a (w 2),a (w 3)] := by
    funext l; fin_cases l <;> rfl
  change H.jet 0 x (a ∘ w) = _
  rw [hv]
  rfl

end Curvature.Terminal.Slots
