import Curvature.Coulomb.Initial.LocalBlock
import Curvature.Geometry.Bochner.Derivative
import Curvature.Hypersurface.Momentum

/-!
# Constraints and evolution on the leaves of a closed slab

For `st:fd038-2:geometry`. In a maximal vacuum slab `-n²dt² + g` the second form k is symmetric,
`Scal(g) = |k|²`, `div k = 0`, `∂_t g^{ab} = 2n k^{ab}`, `Δn = n|k|²` and
`∂_t k = -∇²n + n Ric(g) - 2n k²`. Each identity is read in a local normal block, so it holds on
both time faces, where the time derivative is one sided.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial

open Harmonic (X)
open Chart (Form christoffel curvatureOp ricci scalarCurvature scalarHessian scalarLaplace)
open Connection.Temporal (shape shapeTrace entriesL)
open NormalFoliation (slice k time normSq square)
open Optical
open Optical.NormalData (Event)
open Sobolev (axis)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g g' : E → Form E} {x : E}

theorem christoffel_near (h : g =ᶠ[𝓝 x] g') : christoffel g =ᶠ[𝓝 x] christoffel g' := by
  filter_upwards [h.eventually_nhds] with y hy
  have hy : g =ᶠ[𝓝 y] g' := hy
  rw [christoffel,christoffel,hy.fderiv_eq,hy.eq_of_nhds]

theorem curvatureOp_near (h : g =ᶠ[𝓝 x] g') :
    curvatureOp (christoffel g) x = curvatureOp (christoffel g') x := by
  have hc := christoffel_near h
  rw [curvatureOp,curvatureOp,hc.fderiv_eq,hc.eq_of_nhds]

theorem scalarHessian_near {f f' : E → ℝ} (h : g =ᶠ[𝓝 x] g') (hf : f =ᶠ[𝓝 x] f') :
    scalarHessian g f x = scalarHessian g' f' x := by
  have hd : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ f' := hf.fderiv
  rw [scalarHessian,scalarHessian,Chart.oneFormD,Chart.oneFormD,hd.fderiv_eq,hd.eq_of_nhds,
    (christoffel_near h).eq_of_nhds]

variable [FiniteDimensional ℝ E]

theorem ricci_near (h : g =ᶠ[𝓝 x] g') : ricci g x = ricci g' x := by
  rw [ricci,ricci,Chart.ricciEnd,Chart.ricciEnd,curvatureOp_near h]

theorem scalarCurvature_near (h : g =ᶠ[𝓝 x] g') : scalarCurvature g x = scalarCurvature g' x := by
  rw [scalarCurvature,scalarCurvature,h.eq_of_nhds,ricci_near h]

end Near

variable {J : Time.Domain} (P : SlabMetric J) {w : Event}

/-- The covariant derivative `(∇_u k)(v,y)` of the second form on the leaf through w. -/
def secondDerivative (w : Event) (u v y : X) : ℝ :=
  fderiv ℝ (slice (shape P) w.1) w.2 u v y -
    shape P w (christoffel (slice P.h w.1) w.2 u v) y -
    shape P w v (christoffel (slice P.h w.1) w.2 u y)

namespace LocalBlock

variable {P} {U : Set Event} {n : Event → ℝ} {h : Event → Form X} (B : LocalBlock P U n h)
include B

/-- The time derivative within the time interval, one sided at its ends. -/
theorem time_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Event → F}
    (hg : ContDiffOn ℝ ∞ g U) (he : EqOn g f (P.slab ∩ U)) (hw : w ∈ P.slab ∩ U) :
    HasDerivWithinAt (fun s : ℝ => f (s,w.2)) (fderiv ℝ g w (time X)) J.carrier w.1 := by
  have hd := ((hg.contDiffAt (B.block.isOpen.mem_nhds hw.2)).differentiableAt
    (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (s,w.2)) (time X) w.1 :=
    (hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)
  refine (hd.comp_hasDerivAt w.1 hl).hasDerivWithinAt.congr_of_eventuallyEq ?_ (he hw).symm
  have hc : Continuous fun s : ℝ => (s,w.2) := by fun_prop
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((B.block.isOpen.preimage hc).mem_nhds hw.2)] with s hs hu
  exact (he ⟨⟨hs,mem_univ _⟩,hu⟩).symm

theorem second_near (hw : w ∈ P.slab ∩ U) :
    (B.block.hypersurface w.1).b =ᶠ[𝓝 w.2] slice (shape P) w.1 := by
  have hc : Continuous fun y : X => (w.1,y) := by fun_prop
  filter_upwards [(B.block.isOpen.preimage hc).mem_nhds hw.2] with y hy
  exact (B.block.hypersurface_b (z := (w.1,y)) hy).trans (B.second_eq ⟨⟨hw.1.1,mem_univ _⟩,hy⟩)

theorem db_eq (hw : w ∈ P.slab ∩ U) (u v y : X) :
    (B.block.hypersurface w.1).db w.2 u v y = secondDerivative P w u v y := by
  have hb := B.second_near hw
  have hh := christoffel_near (B.slice_near B.spatial hw)
  change fderiv ℝ (B.block.hypersurface w.1).b w.2 u v y -
    (B.block.hypersurface w.1).b w.2 (christoffel (slice h w.1) w.2 u v) y -
    (B.block.hypersurface w.1).b w.2 v (christoffel (slice h w.1) w.2 u y) = _
  rw [hb.fderiv_eq,hb.eq_of_nhds,hh.eq_of_nhds]
  rfl

theorem hessian_eq (hw : w ∈ P.slab ∩ U) :
    NormalFoliation.hessian h n w = scalarHessian (slice P.h w.1) (slice P.n w.1) w.2 :=
  (NormalFoliation.hessian_eq_slice B.block.isOpen B.block.lapse hw.2).trans
    (scalarHessian_near (B.slice_near B.spatial hw) (B.slice_near B.lapse hw))

/-- Maximality of the slab holds with all first derivatives in the block. -/
theorem mean_derivative (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) (hw : w ∈ P.slab ∩ U) :
    NormalFoliation.mean h (k n (blockMetric n h)) w = 0 ∧
      fderiv ℝ (NormalFoliation.mean h (k n (blockMetric n h))) w = 0 := by
  have he : EqOn (NormalFoliation.mean h (k n (blockMetric n h))) (fun _ => (0:ℝ))
      (P.slab ∩ U) := fun y hy => (B.mean_eq hy).trans (hm y hy.1)
  exact ⟨he hw,(B.derivative B.block.mean_smooth he hw).symm.trans
    ((hasFDerivWithinAt_const (0:ℝ) w P.slab).fderivWithin (P.unique w hw.1))⟩

end LocalBlock

variable {P} (hw : w ∈ P.slab)
include hw

/-- The second form is symmetric. -/
theorem second_symmetric (u v : X) : shape P w u v = shape P w v u := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  rw [← B.second_eq ⟨hw,hU⟩]
  exact B.block.k_symm hU u v

/-- `∂_t g(u,v) = -2n k(u,v)`. -/
theorem metric_evolution (u v : X) : HasDerivWithinAt (fun s : ℝ => P.h (s,w.2) u v)
    (-2 * P.n w * shape P w u v) J.carrier w.1 := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hs := B.block.spatial
  have hd : ContDiffOn ℝ ∞ (fun y => h y u v) U :=
    (hs.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have he : EqOn (fun y => h y u v) (fun y => P.h y u v) (P.slab ∩ U) := fun y hy => by
    change h y u v = P.h y u v
    rw [B.spatial hy]
  refine (B.time_derivative hd he hz).congr_deriv ?_
  have hf := ((hs.contDiffAt (B.block.isOpen.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt
  rw [(Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hf u) v).fderiv]
  refine (B.block.metric_evolution hU u v).trans ?_
  rw [B.lapse hz,B.second_eq hz]

/-- `∂_t g^{ab} = 2n k^{ab}` with `k^{ab} = g^{ac}g^{bd}k_{cd}`. -/
theorem inverse_evolution (a b : Fin 3) :
    HasDerivWithinAt (fun s : ℝ => (entriesL (P.h (s,w.2)))⁻¹ a b)
      (2 * P.n w * ∑ c, ∑ d, (entriesL (P.h w))⁻¹ a c * (entriesL (P.h w))⁻¹ b d *
        shape P w (axis c) (axis d)) J.carrier w.1 := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : EqOn (fun y => (Chart.gram (h y) e)⁻¹ a b) (fun y => (entriesL (P.h y))⁻¹ a b)
      (P.slab ∩ U) := fun y hy => by
    change (Chart.gram (h y) e)⁻¹ a b = _
    rw [LocalBlock.gram_entries,B.spatial hy]
  refine (B.time_derivative (B.block.smooth_inverse_entry e a b) he hz).congr_deriv ?_
  rw [B.block.inverse_evolution_entries hU e a b,B.block.raised_coordinates hU,B.lapse hz,
    LocalBlock.gram_entries,B.spatial hz,B.second_eq hz]
  simp only [e,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rfl

variable (hv : P.lorentzian.toSmoothMetric.Vacuum) (hm : ∀ p ∈ P.slab, shapeTrace P p = 0)
include hv hm

/-- The Hamiltonian constraint `Scal(g) = |k|²`. -/
theorem hamiltonian : scalarCurvature (slice P.h w.1) w.2 = normSq P.h (shape P) w := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hr := B.ricci_zero hv hz
  have hs := (B.block.hypersurface w.1).signed_scalar (x := w.2) hU
  have h₁ : (B.block.hypersurface w.1).normSq w.2 = normSq P.h (shape P) w := by
    rw [Hypersurface.Slice.normSq,B.block.hypersurface_shape hU,normSq,NormalFoliation.shape,
      NormalFoliation.shape,B.spatial hz,B.second_eq hz]
  have h₂ : scalarCurvature (B.block.hypersurface w.1).g
      ((B.block.hypersurface w.1).L w.2) = 0 := by
    rw [scalarCurvature,B.block.hypersurface_ricci w,hr,ContinuousLinearMap.comp_zero,map_zero]
  have h₃ : scalarCurvature (B.block.hypersurface w.1).h w.2 =
      scalarCurvature (slice P.h w.1) w.2 := scalarCurvature_near (B.slice_near B.spatial hz)
  have h₄ : (B.block.hypersurface w.1).ε = -1 := rfl
  rw [h₁,h₂,h₃,h₄,B.block.hypersurface_ricci w,hr,B.block.hypersurface_mean hU,
    (B.mean_derivative hm hz).1] at hs
  simp only [_root_.zero_apply] at hs
  linarith

/-- The momentum constraint `g^{ab}∇_a k_{bc} = 0`. -/
theorem momentum (v : X) : ∑ a, ∑ b, (entriesL (P.h w))⁻¹ a b *
    secondDerivative P w (axis a) (axis b) v = 0 := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  let s := B.block.hypersurface w.1
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hr := B.ricci_zero hv hz
  obtain ⟨c,hc⟩ : ∃ c : Basis (Fin 3) ℝ X, ∀ i j, s.h w.2 (c i) (c j) = if i = j then 1 else 0 := by
    change ∃ c : Basis (Fin 3) ℝ X, ∀ i j, h w (c i) (c j) = if i = j then 1 else 0
    rw [B.spatial hz]
    exact exists_ortho_frame (B := (P.h w).toBilinForm) (P.h_symm hw) (fun v => P.h_pos hw v)
      finrank_euclideanSpace_fin
  have hs := s.momentum hU c hc v
  have hd : fderiv ℝ s.mean w.2 = 0 := by
    have hn : s.mean =ᶠ[𝓝 w.2] fun _ => (0:ℝ) := by
      have hc : Continuous fun y : X => (w.1,y) := by fun_prop
      filter_upwards [(B.block.isOpen.preimage hc).mem_nhds hU] with y hy
      exact (B.block.hypersurface_mean (z := (w.1,y)) hy).trans
        (B.mean_derivative hm (w := (w.1,y)) ⟨⟨hw.1,mem_univ _⟩,hy⟩).1
    exact hn.fderiv_eq.trans (hasFDerivAt_const (0:ℝ) w.2).fderiv
  have hg : ricci s.g (s.L w.2) = 0 := (B.block.hypersurface_ricci w).trans hr
  rw [hd,hg,_root_.zero_apply,sub_zero,_root_.zero_apply,_root_.zero_apply,mul_zero,
    Hypersurface.Slice.divergence,Chart.traceL_eq_sum _ e] at hs
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hs
  have hi := B.block.inverse_coordinate hU e a (h w (s.shapeDerivative w.2 (e a) v))
  rw [(B.block.spatial_invertible hU).inverse_apply_self,LocalBlock.gram_entries,
    B.spatial hz] at hi
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hi.symm
  rw [← B.spatial hz,← B.db_eq hz]
  refine congrArg _ ((s.db_symm hU _ _ _).trans ?_)
  rw [← s.shapeDerivative_lower hU]
  simp only [e,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rfl

/-- The lapse equation `Δ_g n = n|k|²`. -/
theorem lapse_equation : scalarLaplace (slice P.h w.1) (slice P.n w.1) w.2 =
    P.n w * normSq P.h (shape P) w := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hl := B.block.maximal_lapse_of_deriv hU (B.ricci_zero hv hz)
    (by rw [(B.mean_derivative hm hz).2]; rfl)
  rw [NormalFoliation.laplacian,B.hessian_eq hz,normSq,NormalFoliation.shape,B.lapse hz,
    B.spatial hz,B.second_eq hz] at hl
  exact hl

/-- `∂_t k = -∇²n + n Ric(g) - 2n k²` with `(k²)_{ab} = k_{ac}g^{cd}k_{db}`. -/
theorem second_evolution (u v : X) : HasDerivWithinAt (fun s : ℝ => shape P (s,w.2) u v)
    (-scalarHessian (slice P.h w.1) (slice P.n w.1) w.2 u v +
      P.n w * ricci (slice P.h w.1) w.2 u v - 2 * P.n w * square P.h (shape P) w u v)
    J.carrier w.1 := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hk := B.block.k_smooth
  have hd : ContDiffOn ℝ ∞ (fun y => k n (blockMetric n h) y u v) U :=
    (hk.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have he : EqOn (fun y => k n (blockMetric n h) y u v) (fun y => shape P y u v) (P.slab ∩ U) :=
    fun y hy => by
      change k n (blockMetric n h) y u v = _
      rw [B.second_eq hy]
  refine (B.time_derivative hd he hz).congr_deriv ?_
  have hf := ((hk.contDiffAt (B.block.isOpen.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt
  rw [(Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hf u) v).fderiv]
  have hR : ricci (slice h w.1) w.2 = ricci (slice P.h w.1) w.2 :=
    ricci_near (B.slice_near B.spatial hz)
  refine (B.block.adm hU (B.ricci_zero hv hz) u v).trans ?_
  rw [(B.mean_derivative hm hz).1,B.hessian_eq hz,hR,
    NormalFoliation.square_apply,NormalFoliation.square_apply,NormalFoliation.shape,
    NormalFoliation.shape,B.lapse hz,B.spatial hz,B.second_eq hz]
  ring

end Curvature.Coulomb.Initial
