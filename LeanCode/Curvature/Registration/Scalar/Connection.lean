import Curvature.Registration.Scalar.Flow.Basic
import Curvature.Geometry.NormalLapse.Patch

/-!
# Connection coefficients along a complete product line

For `sc:registration:scalar-existence`, a fixed spatial chart gives
coordinates on the entire time slab. Local ambient representatives of
the product metric need not agree away from the slab. The lapse and
the induced spatial form fix their values on the slab, hence also the
Christoffel symbols at each of its two time faces.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)
open NormalLapse (Patch Product)

local notation "S" => 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace X N] [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {χ : OpenPartialHomeomorph N X} {z : Domain}

/-- A total function in the product coordinates. At each point of
the slab, any patch through the point gives the same operator. -/
def connection (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (F : ℝ × N → M) (J : Time.Domain) (t : M → ℝ) (χ : OpenPartialHomeomorph N X)
    (z : Domain) : Domain →L[ℝ] Domain := by
  classical
  exact if h : ∃ C : Patch I g J t F χ, z ∈ C.W then
    Chart.christoffel h.choose.B z (1,0) else 0

theorem patch_lapse (C : Patch I g J t F χ) (hz : z ∈ (J.carrier ×ˢ χ.target) ∩ C.W) :
    C.n z = lapse I g t (F (z.1,χ.symm z.2)) := by
  obtain ⟨s,y⟩ := z
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hz.1.2
  simp only [χ.left_inv hx]
  exact C.lapse s hz.1.1 x hx hz.2

theorem patch_metric_eq (C D : Patch I g J t F χ) :
    EqOn C.B D.B ((J.carrier ×ˢ χ.target) ∩ (C.W ∩ D.W)) := by
  rintro ⟨s,y⟩ ⟨⟨hs,hy⟩,hc,hd⟩
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [C.block.block _ hc,D.block.block _ hd,C.lapse _ hs _ hx hc,D.lapse _ hs _ hx hd,
    C.spatial _ hs _ hx hc,D.spatial _ hs _ hx hd]

theorem patch_christoffel_eq (C D : Patch I g J t F χ) :
    EqOn (Chart.christoffel C.B) (Chart.christoffel D.B)
      ((J.carrier ×ˢ χ.target) ∩ (C.W ∩ D.W)) :=
  C.block.ambient.christoffel_eqOn D.block.ambient
    ((J.uniqueDiff.prod χ.open_target.uniqueDiffOn).inter (C.block.isOpen.inter D.block.isOpen))
    (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (patch_metric_eq C D)

theorem connection_eq (C : Patch I g J t F χ) (hz : z ∈ (J.carrier ×ˢ χ.target) ∩ C.W) :
    connection I g F J t χ z = Chart.christoffel C.B z (1,0) := by
  have h : ∃ D : Patch I g J t F χ, z ∈ D.W := ⟨C,hz.2⟩
  rw [connection,dif_pos h,patch_christoffel_eq h.choose C ⟨hz.1,h.choose_spec,hz.2⟩]

variable [IsManifold I ∞ M] [IsManifold S ∞ N]
    (P : Product (V := X) I g J t F) (hχ : χ ∈ maximalAtlas S ∞ N)

include P hχ

theorem patch_at (hz : z ∈ J.carrier ×ˢ χ.target) :
    ∃ C : Patch I g J t F χ, z ∈ C.W := by
  obtain ⟨s,y⟩ := z
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hz.2
  exact P.patch hχ hz.1 hx

theorem lapse_extends (hz : z ∈ J.carrier ×ˢ χ.target) :
    Coarea.ExtendsAt ∞ (J.carrier ×ˢ χ.target) z
      (fun y => lapse I g t (F (y.1,χ.symm y.2))) := by
  obtain ⟨C,hc⟩ := patch_at P hχ hz
  exact ⟨C.n,C.W,C.block.isOpen,hc,C.block.lapse,fun _ hy => patch_lapse C hy⟩

theorem connection_extends (hz : z ∈ J.carrier ×ˢ χ.target) :
    Coarea.ExtendsAt ∞ (J.carrier ×ˢ χ.target) z (connection I g F J t χ) := by
  obtain ⟨C,hc⟩ := patch_at P hχ hz
  exact ⟨fun y => Chart.christoffel C.B y (1,0),C.W,C.block.isOpen,hc,
    C.block.ambient.smooth_christoffel.clm_apply contDiffOn_const,fun _ hy =>
      (connection_eq C hy).symm⟩

theorem coefficients {T : ℝ} {A : Target → Target}
    {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    (hJ : J.carrier = Icc 0 T) (hT : 0 < T)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (ha : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C) (hb : ∃ C : ℝ, ∀ x, ‖B x‖ ≤ C) :
    Coefficients T χ.target (fun z => lapse I g t (F (z.1,χ.symm z.2)))
      (connection I g F J t χ) A B := by
  refine ⟨hT,χ.open_target,fun _ _ => lapse_pos (P.timelike _),?_,?_,hA,hB,ha,hb⟩
  · rw [← hJ]
    exact fun _ hz => lapse_extends P hχ hz
  · rw [← hJ]
    exact fun _ hz => connection_extends P hχ hz

end Curvature.Registration.Scalar
