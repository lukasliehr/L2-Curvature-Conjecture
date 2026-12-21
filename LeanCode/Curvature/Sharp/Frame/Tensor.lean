import Curvature.Sharp.Frame.Spatial
import Curvature.Sharp.Frame.Characterization

/-!
# Geometric representatives for the two real spaces

Every smooth compact test with real entries comes from an actual
mixed tensor on the plane. To reconstruct a covector test, prescribe
its two coordinate insertions, leaving all older slots unchanged.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} (L : Leaf K)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

variable {p q : ℕ}

theorem compact_iff (F : X → Tensor X p q) :
    HasCompactSupport (L.list F) ↔ HasCompactSupport F := by
  have he : Function.support (L.list F) = Function.support F := by
    ext x
    simp [Function.mem_support,list]
  rw [hasCompactSupport_def,hasCompactSupport_def,he]

theorem tensor_test (p q : ℕ) (f : Test (p+q)) :
    Regular (L.tensor p q f) ∧ HasCompactSupport (L.tensor p q f) := by
  rw [L.smooth_iff,← L.compact_iff,L.list_tensor]
  exact ⟨f.contDiff,f.hasCompactSupport⟩

def assemble (Y : Fin 2 → X → Tensor X p q) (x : X) : Tensor X p (q+1) :=
  (Tensor.components basis _ _).symm fun ij =>
    Tensor.components basis p q (Y (ij.2 0) x) (ij.1,Fin.tail ij.2)

theorem slot_assemble (Y : Fin 2 → X → Tensor X p q) (i : Fin 2) :
    slot (assemble Y) i = Y i := by
  funext x
  apply (Tensor.components basis _ _).injective
  funext ⟨I,J⟩
  rw [Spatial.slot_entry,assemble,LinearEquiv.apply_symm_apply]
  simp only [Fin.cons_zero,Fin.tail_cons]

theorem assemble_regular {Y : Fin 2 → X → Tensor X p q} (h : ∀ i, Regular (Y i)) :
    Regular (assemble Y) := by
  intro I J
  simp only [assemble,LinearEquiv.apply_symm_apply]
  exact h _ _ _

theorem assemble_compact {Y : Fin 2 → X → Tensor X p q} (h : ∀ i, HasCompactSupport (Y i)) :
    HasCompactSupport (assemble Y) := by
  refine HasCompactSupport.intro (K := ⋃ i, tsupport (Y i)) (isCompact_iUnion h) ?_
  intro x hx
  have he (i) : Y i x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (mem_iUnion.mpr ⟨i,h⟩))
  apply (Tensor.components basis _ _).injective
  funext ⟨I,J⟩
  simp only [assemble,LinearEquiv.apply_symm_apply,he,map_zero,Pi.zero_apply]

theorem test_tensor (p q : ℕ) (z : (L.bundle (p+q)).formTests)
    (hz : ∀ x i, Heat.Plane.Fibre.imag (z.val x i) = 0) :
    ∃ Z : X → Tensor X p (q+1), Regular Z ∧ HasCompactSupport Z ∧ L.formRows Z = z.val := by
  let B := L.bundle (p+q)
  have he (i : Fin 2) : B.im (B.component z i).val = 0 := funext fun x => hz x i
  choose f hf using fun i => L.real_test (B.component z i) (he i)
  let Y := fun i => L.tensor p q (f i)
  have hy (i) : Regular (Y i) ∧ HasCompactSupport (Y i) := L.tensor_test p q (f i)
  refine ⟨assemble Y,assemble_regular (fun i => (hy i).1),assemble_compact (fun i => (hy i).2),?_⟩
  funext x i
  change L.pureSection (L.list (slot (assemble Y) i)) x = _
  rw [slot_assemble]
  unfold Y
  rw [L.list_tensor]
  exact congrArg (fun t : B.tests => t.val x) (hf i)

theorem tensor_weak (p q : ℕ) {u : L.Pivot (p+q)} {w : L.Covectors (p+q)}
    (h : ∀ Z : X → Tensor X p (q+1), Regular Z → HasCompactSupport Z →
      (∫ x, (L.P.formPair x ((L.bundle (p+q)).covectorRep L.P w.val x)
        (L.formRows Z x)).re ∂L.P.μ) =
      ∫ x, ⟪L.list (adjoint L.P Z) x,u x⟫_ℝ ∂L.P.μ) : L.Weak u w := by
  apply L.weak_integral
  intro z hz
  obtain ⟨Z,hZ,hk,hz'⟩ := L.test_tensor p q z hz
  rw [← hz',L.adjoint_spatial hZ,h Z hZ hk]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [L.pureSection_apply,L.pureSection_apply]
  exact (congrArg Complex.re (Complexified.inner_embed (L.list (adjoint L.P Z) x) (u x))).symm

end Leaf
end Curvature.Sharp.Frame
