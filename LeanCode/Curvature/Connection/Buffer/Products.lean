import Curvature.Connection.Buffer.Bounded
import Curvature.Einstein.State.Composition.Basic

/-!
# Products in finite-order bounded classical spaces

The construction for Lemma 39.7 collects the bounded bilinear maps
in the Leibniz expansion. The same collection over the weak L² slots
is used for the Sobolev multiplier.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Connection.Buffer

open Weighted (X Index JetIndex degree)
open Mixed (derivs subindices unitIndex word binomial)
open Sobolev (axis)
open Einstein.Iteration (applyBC)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℕ}

def bundle (A : JetIndex r → E →L[ℝ] F →L[ℝ] G) (T : Submodule ℝ (Tuple r G))
    (h : ∀ x y, WithLp.toLp 1 (fun α => A α x y) ∈ T) :
    E →L[ℝ] F →L[ℝ] T := by
  let L : E →ₗ[ℝ] F →ₗ[ℝ] T :=
    { toFun := fun x => (join (fun α => A α x)).toLinearMap.codRestrict T (h x)
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        exact PiLp.ext fun α => congrArg (fun L : F →L[ℝ] G => L y) (map_add (A α) u v)
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        exact PiLp.ext fun α => congrArg (fun L : F →L[ℝ] G => L y) (map_smul (A α) c u) }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := E) (F := F) (G := T) L (∑ α, ‖A α‖) fun x y => ?_
  change ‖(WithLp.toLp 1 fun α => A α x y : Tuple r G)‖ ≤ _
  rw [PiLp.norm_eq_of_L1,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun α _ => (A α).le_opNorm₂ x y

theorem bundle_apply (A : JetIndex r → E →L[ℝ] F →L[ℝ] G) (T : Submodule ℝ (Tuple r G))
    (h : ∀ x y, WithLp.toLp 1 (fun α => A α x y) ∈ T)
    (x : E) (y : F) (α : JetIndex r) : (bundle A T h x y).val α = A α x y := rfl

def slot (R : JetIndex r → E →L[ℝ] F) (α : Index) : E →L[ℝ] F :=
  if h : α ∈ Sobolev.indices 3 r then R ⟨α,h⟩ else 0

theorem slot_eq (R : JetIndex r → E →L[ℝ] F) {α : Index} (h : degree α ≤ r) :
    slot R α = R ⟨α,Weighted.mem_indices.mpr h⟩ := dif_pos (Weighted.mem_indices.mpr h)

def expansion {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : (X →ᵇ E) →L[ℝ] V →L[ℝ] G) (R : JetIndex r → U →L[ℝ] V) (α : JetIndex r) :
    Cb r E →L[ℝ] U →L[ℝ] G :=
  ∑ β ∈ subindices α.val, (binomial α.val β : ℝ) • B.bilinearComp
    (slot (r := r) Cb.read β) (slot R (α.val-β))

theorem expansion_apply {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : (X →ᵇ E) →L[ℝ] V →L[ℝ] G) (R : JetIndex r → U →L[ℝ] V) (α : JetIndex r)
    (u : Cb r E) (v : U) :
    expansion B R α u v = ∑ β ∈ subindices α.val,
      (binomial α.val β : ℝ) • B (slot (r := r) Cb.read β u) (slot R (α.val-β) v) := by
  simp only [expansion,sum_apply,smul_apply,
    ContinuousLinearMap.bilinearComp_apply]

namespace Cb

def productBC (B : E →L[ℝ] F →L[ℝ] G) :
    (X →ᵇ E) →L[ℝ] (X →ᵇ F) →L[ℝ] (X →ᵇ G) :=
  (applyBC F G).comp (B.compLeftContinuousBounded X)

theorem productBC_apply (B : E →L[ℝ] F →L[ℝ] G) (u : X →ᵇ E) (v : X →ᵇ F) (x : X) :
    productBC B u v x = B (u x) (v x) := rfl

theorem product_jet (B : E →L[ℝ] F →L[ℝ] G) (u : Cb r E) (v : Cb r F)
    (α : JetIndex r) :
    ⇑(expansion (productBC B) read α u v) =
      derivs axis α.val (fun x => B (field u x) (field v x)) := by
  have ha := Weighted.mem_indices.mp α.property
  rw [product B (regular u) (regular v) ha,expansion_apply]
  funext x
  rw [BoundedContinuousFunction.sum_apply]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [BoundedContinuousFunction.smul_apply,productBC_apply,slot_eq _ ((left_degree hβ).trans ha),
    slot_eq _ ((right_degree _ _).trans ha),represents,represents,Nat.cast_smul_eq_nsmul]

def multiply (r : ℕ) (B : E →L[ℝ] F →L[ℝ] G) : Cb r E →L[ℝ] Cb r F →L[ℝ] Cb r G :=
  bundle (expansion (productBC B) read) (Cb r G) fun u v =>
    mem (f := fun x => B (field u x) (field v x))
      ((B.contDiff.comp (regular u)).clm_apply (regular v)) (product_jet B u v)

theorem multiply_apply (B : E →L[ℝ] F →L[ℝ] G) (u : Cb r E) (v : Cb r F) :
    field (multiply r B u v) = fun x => B (field u x) (field v x) :=
  (product_jet B u v (zero r)).trans (Mixed.derivs_zero axis _)

end Cb
end Curvature.Connection.Buffer
