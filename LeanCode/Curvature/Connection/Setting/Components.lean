import Curvature.Connection.Setting.External

/-!
# Smooth one-forms and bilinear forms in a signed orthonormal frame

For Definitions 37.1–2 (`st:connection:setting`, `st:connection:connection`).
Smoothness of all entries in the given frame supplies open representatives
of the components in an arbitrary coordinate basis. The scalar coordinates
in a fixed value space can be treated separately.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Tensor Coarea
namespace External

section Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {u v : E → ℝ}

theorem extend_mul (hu : ExtendsAt ∞ S x u) (hv : ExtendsAt ∞ S x v) :
    ExtendsAt ∞ S x (fun y => u y * v y) := by
  obtain ⟨U,P,ho,hx,hs,he⟩ := hu
  obtain ⟨V,Q,ho',hx',hs',he'⟩ := hv
  refine ⟨fun y => U y * V y,P ∩ Q,ho.inter ho',⟨hx,hx'⟩,
    (hs.mono inter_subset_left).mul (hs'.mono inter_subset_right),
    fun y hy => congrArg₂ (· * ·) (he ⟨hy.1,hy.2.1⟩) (he' ⟨hy.1,hy.2.2⟩)⟩

theorem extend_sum {κ : Type*} [Fintype κ] {w : κ → E → ℝ}
    (h : ∀ i, ExtendsAt ∞ S x (w i)) : ExtendsAt ∞ S x (fun y => ∑ i, w i y) := by
  unfold ExtendsAt at h
  choose f U ho hx hs he using h
  refine ⟨fun y => ∑ i, f i y, ⋂ i, U i, isOpen_iInter_of_finite ho,
    mem_iInter.mpr hx, ContDiffOn.sum (fun i _ => (hs i).mono (iInter_subset _ i)), ?_⟩
  exact fun y hy => Finset.sum_congr rfl fun i _ =>
    he i ⟨hy.1,mem_iInter.mp hy.2 i⟩

theorem extend_eq (hu : ExtendsAt ∞ S x u) (he : ∀ y, u y = v y) :
    ExtendsAt ∞ S x v := (funext he : u = v) ▸ hu

end Scalar

variable {E H M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hg : SmoothMetric I g) (e : κ → ∀ p : M, TangentSpace I p) (ε : κ → ℝ)
    (hs : ∀ i, SmoothField I (e i))
    (hr : ∀ p : M, ∀ v : TangentSpace I p, v = ∑ i, (ε i * g p v (e i p)) • e i p)
    {a : M} {x : E}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem extend_scalar {f : M → ℝ} (hf : SmoothScalar I f)
    (hx : x ∈ (extChartAt I a).target) :
    ExtendsAt ∞ (extChartAt I a).target x (fun y => f ((extChartAt I a).symm y)) := by
  obtain ⟨p,hp,rfl⟩ := (extChartAt I a).surjOn hx
  obtain ⟨u,D,A⟩ := hf p a hp
  refine ⟨u,D,A.isOpen,A.mem,A.smooth,?_⟩
  intro y hy
  obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hy.1
  dsimp only
  rw [(extChartAt I a).left_inv hq, A.agrees _ hq hy.2]

include hg hs in
omit [Fintype κ] in
theorem extend_coordinate (hx : x ∈ (extChartAt I a).target) (v : E) (i : κ) :
    ExtendsAt ∞ (extChartAt I a).target x
      (fun y =>
        let q := (extChartAt I a).symm y
        ε i * g q ((chartD I a q).inverse v) (e i q)) := by
  obtain ⟨p,hp,rfl⟩ := (extChartAt I a).surjOn hx
  obtain ⟨G,U,A⟩ := hg.local_extension p a hp
  obtain ⟨Y,V,B⟩ := hs i p a hp
  refine ⟨fun y => ε i * G y v (Y y),U ∩ V,A.metric.isOpen.inter B.isOpen,
    ⟨A.mem,B.mem⟩,contDiffOn_const.mul
      (((A.metric.smooth.mono inter_subset_left).clm_apply contDiffOn_const).clm_apply
        (B.smooth.mono inter_subset_right)),?_⟩
  intro y hy
  obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hy.1
  dsimp only
  rw [(extChartAt I a).left_inv hq, ← A.eval hq hy.2.1,
    (chartD_invertible I hq).self_apply_inverse, B.eval hq hy.2.2]

private theorem eval_one {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : Tensor V 0 1) (u : Fin 0 → Dual ℝ V) (w : Fin 1 → V) :
    evaluate u w F = oneFormEquiv V F (w 0) := by
  induction F using Tensor.induction (finBasis ℝ V) with
  | zero => simp
  | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]
  | smul t a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | elem v a => simp

include hg hs hr

theorem regular_one (b : Basis ι ℝ E) (η : ∀ p : M, Dual ℝ (TangentSpace I p))
    (hη : ∀ i, SmoothScalar I (fun p => η p (e i p))) :
    RegularTensor I b ∞ (one I η) := by
  intro a x hx l m
  refine extend_eq (extend_sum (fun i => extend_mul
    (extend_coordinate hg e ε hs hx (b (m 0)) i) (extend_scalar (hη i) hx))) ?_
  intro y
  let q := (extChartAt I a).symm y
  letI := tangent_finite I q
  simp only [tensorEntry, one, eval_one, LinearEquiv.apply_symm_apply]
  exact (by
    have H := congrArg (η q) (hr q ((chartD I a q).inverse (b (m 0))))
    simp only [map_sum, map_smul, smul_eq_mul] at H
    exact H.symm)

theorem regular_two (b : Basis ι ℝ E) (W : ∀ p : M, LinearMap.BilinForm ℝ (TangentSpace I p))
    (hW : ∀ i j, SmoothScalar I (fun p => W p (e i p) (e j p))) :
    RegularTensor I b ∞ (two I W) := by
  intro a x hx l m
  refine extend_eq (extend_sum (fun i => extend_mul (extend_coordinate hg e ε hs hx (b (m 1)) i)
    (extend_sum fun j => extend_mul (extend_coordinate hg e ε hs hx (b (m 0)) j)
      (extend_scalar (hW j i) hx)))) ?_
  intro y
  let q := (extChartAt I a).symm y
  letI := tangent_finite I q
  simp only [tensorEntry, two, ofBilinear_apply]
  have H := congrArg₂ (fun u v => W q u v)
    (hr q ((chartD I a q).inverse (b (m 0)))) (hr q ((chartD I a q).inverse (b (m 1))))
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at H
  exact H.symm

end External
end Curvature.Connection
