import Curvature.Aggregation.CapInputs.NormalPair
import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.Buffer.Angular.ShearGradient

/-!
# Smooth symbols on a slice

For Lemma `st:fd137-2:absolute-caps`. If the values of a spatial tensor symbol on constant vectors
are continuous on the product of a slice and a closed cap, the components in a Borel orthonormal
frame are Borel and at every point bounded in the angle. Their Euclidean length is the metric
length. The normal derivative `Nf` and the section derivative `d_P f` are at most the full spatial
gradient, by contraction with the unit normal and by orthogonal projection.
-/

open Filter Set MeasureTheory Metric Module IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere)
open CapInputs
open Dispersive.Rays (joint_const joint_diff joint_proj)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (projN joint_continuousOn joint_slab slice_invertible)
open TransportCap (SliceFrame)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} (e : SliceFrame G.slab) {t : ℝ}

/-! ### Components in a frame -/

/-- The components in the frame at the point `q` of a spatial tensor with complex values. -/
def components {r : ℕ} (q : Event) (T : Space [×r]→L[ℝ] ℂ) : EuclideanSpace ℂ (Fin r → Fin 3) :=
  WithLp.toLp 2 fun I => T fun i => e.basis q (I i)

/-- A real tensor as a tensor with complex values. -/
def complexify {r : ℕ} (T : Space [×r]→L[ℝ] ℝ) : Space [×r]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousMultilinearMap T

/-- The components `g(X,e_i)` of a spatial vector. -/
def vectorArray (q : Event) (X : Space) : EuclideanSpace ℂ (Fin 1 → Fin 3) :=
  WithLp.toLp 2 fun I => (G.slab.slice q X (e.basis q (I 0)) : ℂ)

variable {e}

theorem components_norm {q : Event} (hq : q.1 ∈ Icc 0 S) {r : ℕ} (T : Space [×r]→L[ℝ] ℂ) :
    ‖components e q T‖ = Canonical.len G.slab q T := by
  rw [Canonical.len_frame (D := G.slab) hq (e.ortho q hq),EuclideanSpace.norm_eq]
  rfl

theorem complexify_length (q : Event) (hq : q.1 ∈ Icc 0 S) {r : ℕ} (T : Space [×r]→L[ℝ] ℝ) :
    Canonical.len G.slab q (complexify T) = Canonical.len G.slab q T := by
  have hb := Canonical.sliceBasis_ortho (D := G.slab) hq
  rw [Canonical.len_frame (D := G.slab) hq hb,Canonical.len_frame (D := G.slab) hq hb]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  exact congrArg (· ^ 2) (Complex.norm_real _)

/-- The components of a covector are those of the raised vector. -/
theorem components_raise {q : Event} (hq : q.1 ∈ Icc 0 S) (a : Space →L[ℝ] ℝ) :
    vectorArray e q (Canonical.raise G.slab q a) = components e q (complexify (one a)) := by
  ext I
  exact congrArg Complex.ofReal (Canonical.raise_pair (D := G.slab) hq a _)

theorem vectorArray_norm {q : Event} (hq : q.1 ∈ Icc 0 S) (X : Space) :
    ‖vectorArray e q X‖ = G.slab.length q X := by
  rw [← Canonical.len_lower (D := G.slab) hq X,← complexify_length q hq,← components_norm hq]
  rfl

/-- The frame vectors are Borel on every slice. -/
theorem frame_slice (ht : t ∈ Icc 0 S) (i : Fin 3) :
    Measurable fun x : Space => e.basis (t,x) i := by
  have h₀ : OpenPartialHomeomorph.refl Space ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := by
    rw [← chartAt_self_eq (x := (0:Space))]
    exact IsManifold.chart_mem_maximalAtlas _
  have h₁ := (e.borel i _ h₀).comp (f := fun x : Space =>
    (⟨(t,x),ht,mem_univ _⟩ : ↥(Icc 0 S ×ˢ (OpenPartialHomeomorph.refl Space).source)))
      measurable_prodMk_left.subtype_mk
  refine (congrArg Measurable (funext fun x => ?_)).mp h₁
  have h₂ : (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (OpenPartialHomeomorph.refl Space) x :
      Space →L[ℝ] Space) = ContinuousLinearMap.id ℝ Space := mfderiv_id
  exact congrArg (fun L : Space →L[ℝ] Space => L (e.basis (t,x) i)) h₂

/-- The components of a continuous symbol on the product of a slice and a compact set of angles are
Borel and at every point bounded in the angle. -/
theorem components_slice (ht : t ∈ Icc 0 S) {B : Set Sphere} (hB : IsCompact B) {r : ℕ}
    {T : Event → Sphere → Space [×r]→L[ℝ] ℂ} (h₁ : ∀ v : Fin r → Space,
      ContinuousOn (fun p : Space × Sphere => T (t,p.1) p.2 v) (univ ×ˢ B)) :
    Measurable (((univ : Set Space) ×ˢ B).restrict
      fun p => components e (t,p.1) (T (t,p.1) p.2)) ∧
    ∀ x, ∃ C, ∀ θ ∈ B, ‖components e (t,x) (T (t,x) θ)‖ ≤ C := by
  constructor
  · let E (l : Fin 3) : Space := EuclideanSpace.single l 1
    have h₂ (x : Space) (θ : Sphere) (I : Fin r → Fin 3) :
        (T (t,x) θ fun i => e.basis (t,x) (I i)) = ∑ L : Fin r → Fin 3,
          (∏ i, (e.basis (t,x) (I i)) (L i)) • T (t,x) θ fun i => E (L i) := by
      have h₃ (v : Space) : v = ∑ l, v l • E l := by
        refine ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm.trans
          (Finset.sum_congr rfl fun l _ => ?_)
        rw [EuclideanSpace.basisFun_apply]
        rfl
      calc (T (t,x) θ fun i => e.basis (t,x) (I i)) =
          T (t,x) θ fun i => ∑ l, (e.basis (t,x) (I i)) l • E l :=
            congrArg (T (t,x) θ) (funext fun i => h₃ _)
        _ = ∑ L : Fin r → Fin 3, T (t,x) θ fun i => (e.basis (t,x) (I i)) (L i) • E (L i) :=
            (T (t,x) θ).toMultilinearMap.map_sum fun i l => (e.basis (t,x) (I i)) l • E l
        _ = _ := Finset.sum_congr rfl fun L _ =>
            (T (t,x) θ).toMultilinearMap.map_smul_univ (fun i => (e.basis (t,x) (I i)) (L i)) _
    have h₄ (i : Fin 3) (l : Fin 3) :
        Measurable fun p : ↥((univ : Set Space) ×ˢ B) => (e.basis (t,p.1.1) i) l :=
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.comp (frame_slice ht i)).comp
        (measurable_fst.comp measurable_subtype_coe)
    have h₅ (I L : Fin r → Fin 3) : Measurable fun p : ↥((univ : Set Space) ×ˢ B) =>
        (∏ i, (e.basis (t,p.1.1) (I i)) (L i)) • T (t,p.1.1) p.1.2 fun i => E (L i) :=
      (Finset.measurable_fun_prod (f := fun i (p : ↥((univ : Set Space) ×ˢ B)) =>
        (e.basis (t,p.1.1) (I i)) (L i)) _ fun i _ => h₄ (I i) (L i)).smul
          (continuousOn_iff_continuous_restrict.mp (h₁ fun i => E (L i))).measurable
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun I => ?_)
    exact (congrArg Measurable (funext fun p : ↥((univ : Set Space) ×ˢ B) =>
      h₂ p.1.1 p.1.2 I)).mpr (Finset.measurable_fun_sum _ fun L _ => h₅ I L)
  · intro x
    refine hB.exists_bound_of_continuousOn ?_
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun I => ?_)
    exact (h₁ fun i => e.basis (t,x) (I i)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun θ hθ => ⟨mem_univ _,hθ⟩

/-! ### The full gradient -/

section Gradient

variable {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere)
include hq

/-- Projection to the section does not increase the length. -/
theorem projection_length (X : Space) :
    G.slab.length q (projN G.phase q θ X) ≤ G.slab.length q X := by
  have h₁ := Buffer.slice_abs_le (D := G.slab) hq (projN G.phase q θ X) X
  have h₂ : G.slab.slice q (projN G.phase q θ X) X =
      G.slab.length q (projN G.phase q θ X) ^ 2 := by
    refine Eq.trans ?_ (Real.sq_sqrt (PhaseSlab.slice_nonneg (D := G.slab) hq _)).symm
    refine Eq.trans ?_ (Canonical.projN_symm G.phase hq _ _).symm
    rw [Canonical.projN_zero G.phase hq (mem_univ θ)]
    exact Canonical.projN_symm G.phase hq _ _
  have h₃ : 0 ≤ G.slab.length q (projN G.phase q θ X) := Real.sqrt_nonneg _
  have h₄ : 0 ≤ G.slab.length q X := Real.sqrt_nonneg _
  rw [h₂,abs_of_nonneg (sq_nonneg _)] at h₁
  nlinarith

variable {f : Event → ℝ} (hf : SmoothFunction (Time.Domain.closedInterval G.pos) Space f)
include hf

/-- The pairing of the slice gradient with a spatial vector. -/
theorem gradient_pair (X : Space) : G.slab.slice q (G.slab.grad q f) X =
    diff (Time.Domain.closedInterval G.pos) f q ((0:ℝ),X) := by
  rw [PositivePhase.grad_diff hf hq,(slice_invertible hq).self_apply_inverse]
  rfl

/-- `|Nf| ≤ |∇f|`, since `N` is a unit vector. -/
theorem normal_le : |G.normalD θ f q| ≤ G.gradient f q := by
  have h₁ : G.slab.length q (PhaseSlab.normal G.phase q θ) = 1 := by
    change √(G.slab.slice q (PhaseSlab.normal G.phase q θ) (PhaseSlab.normal G.phase q θ)) = 1
    rw [PhaseSlab.normal_unit G.phase hq (mem_univ θ),Real.sqrt_one]
  have h₂ := Buffer.slice_abs_le (D := G.slab) hq (G.slab.grad q f)
    (PhaseSlab.normal G.phase q θ)
  rw [h₁,mul_one,gradient_pair hq hf] at h₂
  exact h₂

/-- `(d_P f)^♯ = Π∇f`. -/
theorem raise_section : Canonical.raise G.slab q (Canonical.screenD G.phase q θ f) =
    projN G.phase q θ (G.slab.grad q f) := by
  refine (Canonical.raise_unique (D := G.slab) hq fun X => ?_).symm
  exact (Canonical.projN_symm G.phase hq _ _).trans (gradient_pair hq hf _)

/-- `|d_P f| ≤ |∇f|`, since `Π` is an orthogonal projection. -/
theorem section_le : G.gradP θ f q ≤ G.gradient f q := by
  refine (Canonical.raise_length (D := G.slab) hq _).symm.trans_le ?_
  rw [raise_section hq θ hf]
  exact projection_length hq θ _

end Gradient

/-! ### Continuity on the slice -/

section Continuity

variable {f : Event → Sphere → ℝ} (hf : G.phase.JointFunction f) (ht : t ∈ Icc 0 S)
include hf ht

theorem joint_slice : Continuous fun p : Space × Sphere => f (t,p.1) p.2 :=
  continuousOn_univ.mp ((joint_continuousOn hf).comp (f := fun p : Space × Sphere => ((t,p.1),p.2))
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
      fun _ _ => ⟨⟨ht,mem_univ _⟩,mem_univ _⟩)

theorem normal_continuous : Continuous fun p : Space × Sphere =>
    G.normalD p.2 (fun q => f q p.2) (t,p.1) :=
  joint_slice (joint_diff hf Dispersive.Rays.joint_N) ht

theorem spatial_continuous (v : Space) : Continuous fun p : Space × Sphere =>
    diff (Time.Domain.closedInterval G.pos) (fun q => f q p.2) (t,p.1) ((0:ℝ),v) :=
  joint_slice (joint_diff hf (joint_const v)) ht

theorem section_continuous (v : Space) : Continuous fun p : Space × Sphere =>
    Canonical.screenD G.phase (t,p.1) p.2 (fun q => f q p.2) v := by
  have h₁ := joint_slice (joint_diff hf (joint_proj (joint_const v))) ht
  refine (congrArg Continuous (funext fun p => ?_)).mp h₁
  rw [PhaseSlab.proj_slice]
  rfl

end Continuity

end Curvature.Aggregation.CapTransfer
