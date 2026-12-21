import Curvature.Terminal.Slots.OrderZero.Frame
import Curvature.Sequence.InitialHierarchy
import Curvature.Tensor.Derivative

/-!
# Smooth fields underlying the factor lists

For `init:slots` every field appearing after substituting the
spatial data into a contraction expression is smooth, so equalities
of such fields can be differentiated without making a frame choice.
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

open Sequence.InitialHierarchy (regular_permute covAlong_permute ricci_regular form_regular)
open DivCurl.Recovery.Current (regular_traces covAlong_traces traces_ortho)

namespace Syntax

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g k : BilinearField S M} (hg : IsRiemannian S g)
    (hk : RegularOn b₀ ∞ (ofFormField k) univ) {p : M}
    {s w : ℕ}

local instance tangent (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  tangent_finite S p

local notation "d₀" => data hg hk.coarea

def field (l : List Factor) : Field X M 0 (arity l) :=
  fun p => tensorProduct (atPoint hg hk.coarea p) l

theorem regular_atom (a : Factor) : RegularOn b₀ ∞ (a.value hg hk.coarea) univ := by
  cases a with
  | g => exact smooth_metric hg.toSmoothMetric b₀
  | k => exact hk
  | R n => exact ricci_regular hg n
  | J n => exact form_regular hg hk (n+1)

theorem regular_factors (l : List Factor) : RegularOn b₀ ∞ (field hg hk l) univ := by
  induction l with
  | nil => exact smooth_scalar b₀ isOpen_univ (contMDiffOn_const (c := (1:ℝ)))
  | cons a l ih => exact (regular_atom hg hk a).product ih

theorem regular_term (t : Term s w) : RegularOn b₀ ∞ (t.value hg hk.coarea) univ := by
  let G := fun p => permute t.layout (field hg hk t.factors p)
  have he : RegularOn b₀ ∞ G univ := regular_permute t.layout (regular_factors hg hk t.factors)
  have h := regular_traces hg.toSmoothMetric he
  intro χ hχ i j
  refine ((contDiffOn_const (c := t.coefficient)).smul (h χ hχ i j)).congr ?_
  intro x hx
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hx.1
  rw [Pi.smul_apply',inChart_apply b₀ hχ hq,inChart_apply b₀ hχ hq,Term.value,Term.realize,
    map_smul,Pi.smul_apply]
  rfl

theorem regular_expr (e : Expression s w) : RegularOn b₀ ∞ (e.value hg hk.coarea) univ := by
  induction e with
  | nil =>
    intro χ hχ i j
    rw [Expression.value_nil]
    refine (contDiffOn_const (c := (0:ℝ))).congr ?_
    intro x hx
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hx.1
    rw [inChart_apply b₀ hχ hq,Pi.zero_apply,map_zero]
    rfl
  | cons t e ih =>
    rw [Expression.value_cons]
    exact (regular_term hg hk t).add ih

theorem factors_read (b : Frame hg p) (l : List Factor) (J : Fin (arity l) → Spatial) :
    components b.val 0 _ (field hg hk l p) (Fin.elim0,J) = factors (d₀ b) l J := by
  rw [field,tensorProduct_components,data,factors_eq]

end Syntax
end Curvature.Terminal.Slots
