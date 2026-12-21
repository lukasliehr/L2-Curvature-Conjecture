import Curvature.Registration.Crossing.Compare.Orientation
import Curvature.Registration.GaugeUniqueness

/-!
# Signs and speeds in the physical clock coordinates

For step 3 of `sc:registration:crossing-cap`, the spatial block is
the Gram matrix on the kernel of the physical clock. The time axis
is sent to a nonzero multiple of the reference time vector. The
absolute causal estimate uses the original speed at the cap.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)
open Sobolev (axis)
open Einstein (spacetime spacePart)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {V : Set Einstein.X}

namespace Crossing

variable {m : Gauge.Field} {y : Einstein.X} {d : Einstein.X →L[ℝ] TangentSpace I p}

theorem time_test (hY : ContMDiff I B ∞ Y) (haxis : FutureAxis G N₀ U₁)
    (hp : R1At I g t Y G N₀ U₁ p)
    (hm : ∀ u v, Einstein.metric m y u v = g p (d u) (d v))
    (ht : ∀ u, mvfderiv I t p (d u) = u 0)
    (hs : ∀ u, mvfderiv I (spatial Y) p (d u) = spacePart u) :
    (m y).val 0 0 < 0 := by
  let v := d (axis 0)
  have hv : v ≠ 0 := by
    intro he
    have hh := ht (axis 0)
    change mvfderiv I t p v = _ at hh
    simp [he,axis] at hh
  have he : spaceProjection (mvfderiv I Y p v) = 0 := by
    unfold v
    rw [← spatial_deriv hY,hs]
    ext i
    simp [spacePart,axis]
  have hi := projection_zero _ he
  have hn : mvfderiv I Y p v 0 ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hi
    exact hv ((map_eq_zero_iff _ hp.invertible.injective).mp hi)
  rw [← Einstein.metric_axis,hm,hp.metric]
  change G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p v) < 0
  rw [hi,map_smul (G (Y p)),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) (haxis _ hp.mem).1

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {t₀ T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F t₀ T γ)

include h

theorem space_test (hm : ∀ u v, Einstein.metric m y u v = g p (d u) (d v))
    (ht : ∀ u, mvfderiv I t p (d u) = u 0)
    (hs : ∀ u, mvfderiv I (spatial Y) p (d u) = spacePart u) :
    (Einstein.spatial (m y).val).PosDef := by
  let i := spacetime.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ X)
  let L := d.comp i
  let b := RicciCoordinates.basis 3
  have he : Einstein.spatial (m y).val = Chart.gram (pullForm L (g p)) b := by
    ext j k
    rw [Chart.gram_apply,show b j = axis j from RicciCoordinates.basis_apply j,
      show b k = axis k from RicciCoordinates.basis_apply k]
    change (m y).val j.succ k.succ =
      g p (d (spacetime (0,axis j))) (d (spacetime (0,axis k)))
    rw [Einstein.spacetime_space,Einstein.spacetime_space,← Einstein.metric_axis,hm]
  have hi : Function.Injective L := by
    apply Function.LeftInverse.injective (g := mvfderiv I (spatial Y) p)
    intro w
    change mvfderiv I (spatial Y) p (d (spacetime (0,w))) = w
    rw [hs,Einstein.spacetime_apply,Einstein.spacePart_point]
  have hz (w : X) : mvfderiv I t p (L w) = 0 := by
    change mvfderiv I t p (d (spacetime (0,w))) = 0
    rw [ht]
    rfl
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Einstein.symm (m y)).submatrix Fin.succ
  · intro w hw
    rw [he,star_trivial,Chart.gram,LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact h.space.slab.spatial_positive (hz _) ((map_ne_zero_iff _ hi).mpr
      ((map_ne_zero_iff _ b.equivFun.symm.injective).mpr hw))

theorem speed_test (hp : ClosedData I g t Y L G N₀ U₁ Q Γ C p)
    (hm : ∀ u v, Einstein.metric m y u v = g p (d u) (d v))
    (ht : ∀ u, mvfderiv I t p (d u) = u 0)
    (hs : ∀ u, mvfderiv I (spatial Y) p (d u) = spacePart u)
    (v : Einstein.X) (hv : Einstein.metric m y v v ≤ 0) :
    ‖spacePart v‖ ≤ C * |v 0| := by
  rw [hm] at hv
  have hh := hp.speed_abs h (d v) hv
  rwa [ht,hs] at hh

end Crossing
end Curvature.Registration
