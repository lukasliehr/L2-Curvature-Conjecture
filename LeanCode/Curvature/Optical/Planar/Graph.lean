import Curvature.Optical.Planar.Setting
import Curvature.Initial.TensorLeaf.Frame
import Curvature.Hilbert.Pairings

/-!
# Frame coordinates, the leaf graph and its interpolation norm

For (N2) of `st:planar:norms`, the leaf construction is available
given just the comparable metric. A smooth orthonormal frame can
always be obtained by the triangular coframe. A prescribed parallel
frame, when present, gives the same mixed-slot conventions.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X slab xt)
open Sharp.Frame (Leaf SlabField ListSpace frameLength basis components Word)
open Heat.Plane (Comparable)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal

variable {K T t : ℝ} {p q r : ℕ}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

def metricLeaf (P : Comparable K) : Leaf K ⊤ :=
  Heat.Parameter.unrestricted P (Initial.TensorLeaf.e P) (Initial.TensorLeaf.smooth P)
    (Initial.TensorLeaf.ortho P)

section Graph

variable {M : ℝ≥0∞} (L : Leaf K M)

open scoped Classical in
def fractional (s : ℝ) (F : X → Tensor X p q) : ℝ≥0∞ :=
  if h : MemLp (L.list F) 2 L.P.μ then (L.pair (p+q)).size s (h.toLp _) else ⊤

theorem fractional_outside (s : ℝ) (F : X → Tensor X p q) (h : ¬MemLp (L.list F) 2 L.P.μ) :
    fractional L s F = ⊤ := dif_neg h

theorem graph_gradient_le (u : L.Space r) : ‖L.gradient₁ r u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (L.graph_norm u).symm

/-- The chart represents the covector slot in the orthonormal coframe.
The value of the inner product in the real subspace is the real part
of the Hermitian pairing. -/
theorem graph_pairing (u v : L.Space r) :
    let U := (L.gradient₁ r u).val
    let V := (L.gradient₁ r v).val
    Integrable (fun x => ⟪U x,V x⟫_ℝ) L.P.μ ∧
    (∫ x, |⟪U x,V x⟫_ℝ| ∂L.P.μ) ≤ ‖L.gradient₁ r u‖ * ‖L.gradient₁ r v‖ ∧
    ‖L.gradient₁ r u‖ * ‖L.gradient₁ r v‖ ≤ ‖u‖ * ‖v‖ := by
  intro U V
  have h := Hilbert.inner_pairing (f := U) (g := V)
    EventuallyEq.rfl EventuallyEq.rfl
  exact ⟨h.1,h.2.2,mul_le_mul (graph_gradient_le L u) (graph_gradient_le L v)
    (norm_nonneg _) (norm_nonneg _)⟩

end Graph

namespace Geometry

variable (A : Geometry K T)

/-- Only (P1) and the smooth orthonormal frame with the mixed bound
are used in this instance. -/
def leaf (t : ℝ) (ht : t ∈ Icc 0 T) : Leaf K where
  P := A.P t
  e := A.e t
  smooth i := contDiffOn_univ.mp ((A.smooth i).comp (f := fun x => (t,x))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)
  ortho := A.ortho t ht
  bound := by
    refine le_trans (eLpNorm_mono_enorm ?_) A.bound
    intro x
    rw [enorm_eq_self,← ofReal_norm,Real.norm_of_nonneg
      (show 0 ≤ frameLength (A.P t) (A.e t) x from Real.sqrt_nonneg _)]
    exact le_iSup₂_of_le t ht le_rfl

theorem leaf_eq (hρ : A.Density) (ht : t ∈ Icc 0 T) :
    A.leaf t ht = (A.toSlab hρ).leaf t ht := rfl

theorem length_eq (F : SlabField p q) (ht : t ∈ Icc 0 T) (x : X) :
    A.magnitude F (t,x) = Tensor.metricNorm ((A.P t).riemannian.flat x) (F (t,x)) :=
  ((A.leaf t ht).length_eq x _).symm

theorem pairing (F G : SlabField p q) (ht : t ∈ Icc 0 T) (x : X) :
    Tensor.metricPair ((A.P t).riemannian.flat x) p q (F (t,x)) (G (t,x)) =
      ⟪A.entries F (t,x),A.entries G (t,x)⟫_ℝ :=
  (A.leaf t ht).pairing x _ _

theorem lowers (F : SlabField p q) (ht : t ∈ Icc 0 T) (x : X) (I : Word p) (J : Word q) :
    A.entries F (t,x) (Fin.append I J) =
      Tensor.evaluate (((A.P t).riemannian.flat x) ∘ A.e t x ∘ I) (A.e t x ∘ J) (F (t,x)) :=
  (A.leaf t ht).lowered x _ _ _

theorem scalar_entry (F : SlabField 0 0) (z : Base) (w : Word 0) :
    A.entries F z w = Tensor.scalarEquiv X (F z) := by
  rw [entries,Sharp.Frame.components_apply,Tensor.scalar_component]

end Geometry
end Curvature.Optical.Planar
