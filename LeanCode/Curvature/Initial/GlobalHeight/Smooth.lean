import Curvature.Initial.GlobalHeight.Root
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth global graph map and parameters

For `st:fd057-1:global-height` the local implicit roots agree with
the same inverse on every chart by uniqueness on the entire line.
The parameter domain can be any Euclidean open set.
-/

open Filter Set Matrix Manifold
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology Manifold
noncomputable section

namespace Curvature.Initial.GlobalHeight
open Parabolic.Graph (Label Ambient Plane pointMap)
open RicciCoordinates (Mat)

private theorem local_root {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {Ω : Set P} {G : P × ℝ → ℝ} {φ : P → ℝ} (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G (Ω ×ˢ univ))
    (hr : ∀ p ∈ Ω, ∀ z, G (p,z) = 0 ↔ z = φ p)
    (hd : ∀ p ∈ Ω, deriv (fun z => G (p,z)) (φ p) ≠ 0) : ContDiffOn ℝ ∞ φ Ω := by
  intro p hp
  obtain ⟨A,B,F,hA,hpA,_,_,_,hm,hs,_,he,_⟩ :=
    scalar_implicit (ho.prod isOpen_univ) hg
      (show (p,φ p) ∈ Ω ×ˢ univ from ⟨hp,trivial⟩) ((hr p hp _).mpr rfl) (hd p hp)
  have heq : EqOn φ F (A ∩ Ω) := by
    intro q hq
    exact ((hr q hq.2 _).mp ((he q hq.1 _ (hm hq.1)).mpr rfl)).symm
  exact ((hs.contDiffAt (hA.mem_nhds hpA)).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem ((hA.inter ho).mem_nhds ⟨hpA,hp⟩))).contDiffWithinAt

namespace Data
variable {Q : Mat 3} {U : Ambient → ℝ} {δ : ℝ} (h : Data Q U δ)
include h

theorem residual_iff (w : Label) (z : ℝ) :
    residual Q U (w,z) = 0 ↔ z = height Q U w :=
  sub_eq_zero.trans (h.root_iff w z)

theorem simple (w : Label) :
    deriv (fun z => residual Q U (w,z)) (height Q U w) ≠ 0 := by
  change deriv (fun z => V Q U w.2 z - w.1) _ ≠ 0
  rw [deriv_sub_const]
  exact ((by norm_num : (0:ℝ) < 3/4).trans_le (h.dz _ _)).ne'

theorem smooth_height : ContDiff ℝ ∞ (height Q U) := by
  have hc : ContDiff ℝ ∞ (residual Q U) :=
    (h.smooth.comp ((euclideanOperator Q).contDiff.comp
      (pointMap.contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd)))).sub contDiff_fst.fst
  exact contDiffOn_univ.mp (local_root isOpen_univ hc.contDiffOn
    (fun p _ => h.residual_iff p) (fun p _ => h.simple p))

theorem unique : ∃! F : Label → ℝ, ContDiff ℝ ∞ F ∧ ∀ w : Label, V Q U w.2 (F w) = w.1 :=
  ⟨height Q U,⟨h.smooth_height,h.level⟩,fun _ hF => funext fun w => (h.root_iff w _).mp (hF.2 w)⟩

theorem smooth_Y : ContDiff ℝ ∞ (Y Q U) :=
  (euclideanOperator Q).contDiff.comp (pointMap.contDiff.comp
    (contDiff_snd.prodMk h.smooth_height))

theorem smooth_inverse : ContDiff ℝ ∞ (inverse Q U) :=
  h.smooth.prodMk (EntireGraph.foot_smooth Q)

def diffeo : Label ≃ₘ^∞⟮𝓘(ℝ,Label),𝓘(ℝ,Ambient)⟯ Ambient where
  toFun := Y Q U
  invFun := inverse Q U
  left_inv := h.left
  right_inv := h.right
  contMDiff_toFun := contMDiff_iff_contDiff.mpr h.smooth_Y
  contMDiff_invFun := contMDiff_iff_contDiff.mpr h.smooth_inverse

end Data

section Parameter
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem matrix_apply {S : Set P} {Q : P → Mat 3} {u : P → Ambient}
    (hq : ∀ i j, ContDiffOn ℝ ∞ (fun z => Q z i j) S) (hu : ContDiffOn ℝ ∞ u S) :
    ContDiffOn ℝ ∞ (fun z => euclideanOperator (Q z) (u z)) S := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  change ContDiffOn ℝ ∞ (fun z => ∑ j, Q z i j * u z j) S
  exact ContDiffOn.sum fun j _ =>
    (hq i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hu)

variable [CompleteSpace P] {Λ : Set P} {Q : P → Mat 3} {U : P → Ambient → ℝ} {δ : P → ℝ}

theorem joint (ho : IsOpen Λ) (hq : ∀ i j, ContDiffOn ℝ ∞ (fun z => Q z i j) Λ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry U) (Λ ×ˢ univ))
    (h : ∀ z ∈ Λ, Data (Q z) (U z) (δ z)) :
    ContDiffOn ℝ ∞ (fun z : P × Label => height (Q z.1) (U z.1) z.2) (Λ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : P × Label => Y (Q z.1) (U z.1) z.2) (Λ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : P × Ambient => inverse (Q z.1) (U z.1) z.2) (Λ ×ˢ univ) := by
  let G (z : (P × Label) × ℝ) := residual (Q z.1.1) (U z.1.1) (z.1.2,z.2)
  have hg : ContDiffOn ℝ ∞ G ((Λ ×ˢ univ) ×ˢ univ) := by
    have hm : ContDiffOn ℝ ∞ (fun z : (P × Label) × ℝ =>
        euclideanOperator (Q z.1.1) (pointMap (z.1.2.2,z.2))) ((Λ ×ˢ univ) ×ˢ univ) :=
      matrix_apply (fun i j => (hq i j).comp contDiffOn_fst.fst (fun _ hz => hz.1.1))
        (pointMap.contDiff.comp_contDiffOn (contDiffOn_fst.snd.snd.prodMk contDiffOn_snd))
    exact (hu.comp (contDiffOn_fst.fst.prodMk hm) (fun _ hz => ⟨hz.1.1,trivial⟩)).sub
      contDiffOn_fst.snd.fst
  have hf : ContDiffOn ℝ ∞ (fun z : P × Label => height (Q z.1) (U z.1) z.2) (Λ ×ˢ univ) :=
    local_root (ho.prod isOpen_univ) hg (fun z hz => (h z.1 hz.1).residual_iff z.2)
      (fun z hz => (h z.1 hz.1).simple z.2)
  refine ⟨hf,?_,?_⟩
  · exact matrix_apply (Q := fun z : P × Label => Q z.1)
      (fun i j => (hq i j).comp contDiffOn_fst (fun _ hz => hz.1))
      (pointMap.contDiff.comp_contDiffOn (contDiffOn_snd.snd.prodMk hf))
  · have hm : ContDiffOn ℝ ∞ (fun z : P × Ambient => euclideanOperator (Q z.1)ᵀ z.2) (Λ ×ˢ univ) :=
      matrix_apply (Q := fun z : P × Ambient => (Q z.1)ᵀ)
        (fun i j => (hq j i).comp contDiffOn_fst (fun _ hz => hz.1)) contDiffOn_snd
    exact hu.prodMk (Parabolic.Graph.horizontal.contDiff.comp_contDiffOn hm)

end Parameter
end Curvature.Initial.GlobalHeight
