import Curvature.Optical.Buffer.Distance
import Curvature.Optical.PhaseSlab.Incoming
import Curvature.Optical.PhaseSlab.Rays

/-!
# Global optical rays of a buffer

For `st:fd093-1:buffer-rays`. The map `(t,z,y) ↦ (t,X(t;z,y))` is a smooth diffeomorphism onto the
slab with time vector `nL`, and the point moves with Euclidean speed at most `√Λ`. At every level
the maps `x ↦ X(t;Ψ_{0,ω}(x))` give the ray diffeomorphism of the phase setting. The buffer is a
slab and a phase in the conventions of `st:error-main:setting` and `st:geometry-scope:setting`.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

/-- Smoothness on a product of vector spaces and on the product manifold agree. -/
theorem product_contMDiffOn {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × V → W} {s : Set (ℝ × V)}
    (h : ContDiffOn ℝ ∞ f s) : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,W) ∞ f s := by
  have h1 := h.contMDiffOn
  rwa [← chartedSpaceSelf_prod,modelWithCornersSelf_prod] at h1

namespace BufferSlab

open Angular (Space Sphere ChartPlane planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)

variable {S Λ A : ℝ} (B : BufferSlab S Λ) {t : ℝ}

/-- The buffer as a slab with a phase in the conventions of `st:error-main:setting` (1), (2). -/
def setting : PhaseSlab.Setting 0 S Space Space where
  lt := B.pos
  length := (sub_zero S).trans_le B.S_le
  slab := B.slab
  lapse := fun t ht x => (B.lapse t ht x).2
  complete := fun _ ht => (B.complete ht).1
  vacuum := B.vacuum
  maximal := B.maximal
  phase := B.phase

/-- The generator has Euclidean speed at most `√Λ`. -/
theorem velocity_le (ht : t ∈ Icc 0 S) (θ : Sphere) (x : Space) : ‖B.velocity θ (t,x)‖ ≤ √Λ := by
  have h1 : B.slab.length (t,x) (B.N (t,x) θ) = 1 :=
    (congrArg Real.sqrt (PhaseSlab.normal_unit B.phase (p := (t,x)) ht (mem_univ θ))).trans
      Real.sqrt_one
  have h2 := B.norm_le_length ht x (B.N (t,x) θ)
  rw [h1,mul_one] at h2
  obtain ⟨h3,h4⟩ := B.lapse t ht x
  have h5 : 0 ≤ B.slab.n (t,x) := le_trans (by norm_num) h3
  rw [velocity,norm_smul,Real.norm_eq_abs,abs_of_nonneg h5]
  exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans h2

namespace Charts

variable {B} (h : B.Charts A) (θ : Sphere)
include h

theorem optical_contDiffOn : ContDiffOn ℝ ∞ (fun p : ℝ × Space => Ψ B.u p.1 θ p.2)
    (Icc 0 S ×ˢ univ) := fun z hz => ((h.slices θ).smooth z hz).regular hz

theorem X_contDiffOn : ContDiffOn ℝ ∞ (B.X θ) (Icc 0 S ×ˢ univ) :=
  fun z hz => ((h.slices θ).inverse_smooth z hz).regular hz

/-- `(t,z,y) ↦ (t,X(t;z,y))` is a smooth diffeomorphism onto the slab with inverse
`(t,x) ↦ (t,Ψ_{t,ω}(x))`, and it carries `∂_t` to `nL`. -/
theorem optical_rays :
    ContDiffOn ℝ ∞ (fun p : ℝ × PhaseSpace θ => (p.1,B.X θ p)) (Icc 0 S ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => (p.1,Ψ B.u p.1 θ p.2)) (Icc 0 S ×ˢ univ) ∧
    (∀ t ∈ Icc 0 S, ∀ x, B.X θ (t,Ψ B.u t θ x) = x) ∧
    (∀ t ∈ Icc 0 S, ∀ y, Ψ B.u t θ (B.X θ (t,y)) = y) ∧
    ∀ t ∈ Icc 0 S, ∀ y, HasDerivWithinAt (fun s => (s,B.X θ (s,y)))
      (B.slab.n (t,B.X θ (t,y)) • B.phase.L (t,B.X θ (t,y)) θ) (Icc 0 S) t := by
  refine ⟨contDiffOn_fst.prodMk (h.X_contDiffOn θ),contDiffOn_fst.prodMk (h.optical_contDiffOn θ),
    fun t ht => h.left θ ht,fun t ht => h.right θ ht,fun t ht y => ?_⟩
  rw [← PhaseSlab.ray_vector B.phase (p := (t,B.X θ (t,y))) ht θ]
  exact (hasDerivWithinAt_id t _).prodMk (h.X_deriv θ ht y)

/-- At fixed labels the point has moved at most `√Λ t`. -/
theorem X_sub (ht : t ∈ Icc 0 S) (y : PhaseSpace θ) :
    ‖B.X θ (t,y) - B.X θ (0,y)‖ ≤ √Λ * t := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have h1 := (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => B.X θ (s,y)) (fun s hs => h.X_deriv θ hs y)
    (fun s hs => B.velocity_le hs θ _) h0 ht
  rwa [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h1

/-- The ray diffeomorphism at the level v, from `[0,S] × P_{0,v,ω}`. -/
def rays (v : ℝ) : PhaseSlab.RayDiffeo B.phase 0 v θ where
  flow := fun p => B.X θ (p.1,Ψ B.u 0 θ p.2)
  back := fun p => B.X θ (0,Ψ B.u p.1 θ p.2)
  maps := fun t ht x hx => (h.u_X θ ht (Ψ B.u 0 θ x)).trans hx
  back_maps := fun t _ x hx =>
    (h.u_X θ (left_mem_Icc.mpr B.pos.le) (Ψ B.u t θ x)).trans hx
  left := fun t ht x _ => by
    rw [h.right θ ht,h.left θ (left_mem_Icc.mpr B.pos.le)]
  right := fun t ht x _ => by
    rw [h.right θ (left_mem_Icc.mpr B.pos.le),h.left θ ht]
  smooth := by
    have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Space => (p.1,Ψ B.u 0 θ p.2)) (Icc 0 S ×ˢ univ) :=
      contDiffOn_fst.prodMk ((h.optical_contDiffOn θ).comp
        (contDiffOn_const.prodMk contDiffOn_snd) fun p _ => ⟨h0,mem_univ _⟩)
    have h2 := (h.X_contDiffOn θ).comp h1 fun p hp => ⟨hp.1,mem_univ _⟩
    exact (product_contMDiffOn h2).mono fun p hp => ⟨hp.1,mem_univ _⟩
  back_smooth := by
    have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Space => ((0:ℝ),Ψ B.u p.1 θ p.2)) (Icc 0 S ×ˢ univ) :=
      contDiffOn_const.prodMk (h.optical_contDiffOn θ)
    have h2 := (h.X_contDiffOn θ).comp h1 fun p hp => ⟨h0,mem_univ _⟩
    exact (product_contMDiffOn h2).mono fun p hp => ⟨hp.1,mem_univ _⟩
  initial := fun x _ => h.left θ (left_mem_Icc.mpr B.pos.le) x
  velocity := fun t ht x _ => (h.X_deriv θ ht (Ψ B.u 0 θ x)).hasFDerivWithinAt.hasMFDerivWithinAt

end Charts
end BufferSlab
end Curvature.Optical.Buffer
