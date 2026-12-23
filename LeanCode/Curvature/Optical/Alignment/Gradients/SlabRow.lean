import Curvature.Optical.Alignment.Gradients.Slab

/-!
# The component gradient in a screen frame on a slab

The identity of Lemma `st:fd115-3:component-identity` with all contractions written in an
orthonormal screen frame, as it is used in Lemma `st:fd115-3:gradients` for `S > 0`. Every factor is
a component of one of the fields `W♭`, `(ΠE_i)♭`, `w_l`, `N^i` or of a field with a block bound.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment.Background

open Angular (Space Sphere planeAt identifyPlane)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (ScreenFrame metric_slice)
open Strategy.Provisional

variable {Λ S : ℝ} (B : Background Λ S) (σ : Sign) (θ : Sphere) (v : planeAt θ) {p : Event}
  (hp : p.1 ∈ Icc 0 S) {e : Fin 2 → ℝ × Space} (he : ScreenFrame (B.datum.phase σ) p θ e)

section Frame
include hp he

theorem screen_pair_of : (B.datum.phase σ).ScreenPair p θ e :=
  have hl := (B.datum.phase σ).laws (p := p) hp (mem_univ θ)
  ⟨fun i => ⟨(hl.symm _ _).trans (he.mem i).1,(hl.symm _ _).trans (he.mem i).2⟩,he.ortho⟩

/-- The screen vectors are orthogonal to the unit normal of the slice. -/
theorem screen_orthogonal (a : Fin 2) : B.g p (e a).2 (B.datum.V σ p θ) = 0 := by
  have h : B.datum.slab.metric p (e a) ((B.datum.phase σ).N p θ) = 0 := (he.mem a).2
  rw [B.datum.phase_N hp,screen_spatial B σ θ hp he a,metric_slice] at h
  change _ * 0 * 0 + B.g p (e a).2 (B.datum.V σ p θ) = 0 at h
  rwa [mul_zero,zero_add] at h

theorem flatW_apply (a : Fin 2) :
    B.flatW σ θ v p ![e a] = B.g p (e a).2 (B.W σ θ v p) := by
  change B.datum.slab.metric p ((B.datum.phase σ).W p θ ((identifyPlane θ).symm v)) (e a) = _
  rw [W_slab B σ θ v hp,screen_spatial B σ θ hp he a]
  refine (metric_slice _ _ _).trans ?_
  change _ * 0 * 0 + B.g p (B.W σ θ v p) (e a).2 = _
  rw [mul_zero,zero_add]
  exact B.symmetric p (mem_slab hp) _ _

/-- The projection of the common frame in the screen frame. -/
theorem proj_legs (i : Fin 3) : (B.datum.phase σ).proj p θ (B.frame p i.succ) =
    ∑ b, B.flatFrame σ θ i p ![e b] • e b := by
  rw [(B.screen_pair_of σ θ hp he).proj hp (mem_univ θ)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [B.flatFrame_apply σ θ hp he,B.frame_succ (mem_slab hp) i]
  conv_lhs => rw [screen_spatial B σ θ hp he b]
  refine congrArg₂ (fun (x : ℝ) (y : ℝ × Space) => x • y) ((metric_slice _ _ _).trans ?_)
    (screen_spatial B σ θ hp he b).symm
  change _ * 0 * 0 + _ = _
  rw [mul_zero,zero_add]
  rfl

/-- The derivative W in the screen frame. -/
theorem W_frame : ((0:ℝ),B.W σ θ v p) = ∑ b, B.flatW σ θ v p ![e b] • e b := by
  have h := (B.screen_pair_of σ θ hp he).proj hp (mem_univ θ)
    ((B.datum.phase σ).W p θ ((identifyPlane θ).symm v))
  rw [PositivePhase.W_screen (P := B.datum.phase σ) hp (mem_univ θ)] at h
  exact (W_slab B σ θ v hp).symm.trans h

/-- The components of `d_Pw_i` in a screen frame. -/
theorem component_frame (i : Fin 3) (a : Fin 2) : B.compD σ θ v i p ![e a] =
    ∑ b, B.flatFrame σ θ i p ![e b] * B.shear σ θ v p ![e a,e b] -
      B.comp σ θ v i p * kappaField B.datum σ θ p ![e a] -
      ∑ b, B.flatW σ θ v p ![e a] *
        (B.flatFrame σ θ i p ![e b] * zetaField B.datum σ θ p ![e b]) -
      (∑ b, B.flatW σ θ v p ![e b] * (B.normalComp σ θ i p * chiField B.datum σ θ p ![e a,e b]) +
        ∑ b, B.flatW σ θ v p ![e b] *
          (B.normalComp σ θ i p * secondField B.datum σ θ p ![e a,e b])) +
      ∑ I : Fin 3 × Fin 3, B.flatFrame σ θ I.1 p ![e a] *
        (B.comp σ θ v I.2 p * B.array p (I.1,I.2,i)) := by
  let P := B.datum.phase σ
  have h₀ := B.component_slab σ θ v hp i (B.screen_orthogonal σ θ hp he a)
  have hs := (screen_spatial B σ θ hp he a).symm
  have h₁ : B.shear σ θ v p ![e a,P.proj p θ (B.frame p i.succ)] =
      ∑ b, B.flatFrame σ θ i p ![e b] * B.shear σ θ v p ![e a,e b] := by
    change P.dchi p θ ((identifyPlane θ).symm v) (e a) (P.proj p θ (B.frame p i.succ)) = _
    rw [B.proj_legs σ θ hp he i,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
  have h₂ : zetaField B.datum σ θ p ![P.proj p θ (B.frame p i.succ)] =
      ∑ b, B.flatFrame σ θ i p ![e b] * zetaField B.datum σ θ p ![e b] := by
    change (P.jet p θ).zeta (P.proj p θ (B.frame p i.succ)) = _
    rw [B.proj_legs σ θ hp he i,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
  have h₃ : chiField B.datum σ θ p ![e a,(0,B.W σ θ v p)] =
      ∑ b, B.flatW σ θ v p ![e b] * chiField B.datum σ θ p ![e a,e b] := by
    change (P.jet p θ).chi (e a) (0,B.W σ θ v p) = _
    rw [B.W_frame σ θ v hp he,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
  have h₄ : secondField B.datum σ θ p ![e a,(0,B.W σ θ v p)] =
      ∑ b, B.flatW σ θ v p ![e b] * secondField B.datum σ θ p ![e a,e b] := by
    change (P.jet p θ).eta (e a) (0,B.W σ θ v p) = _
    rw [B.W_frame σ θ v hp he,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
  have h₅ (j : Fin 3) : B.g p (e a).2 (B.frame p j.succ).2 = B.flatFrame σ θ j p ![e a] := by
    rw [B.flatFrame_apply σ θ hp he]
    exact B.symmetric p (mem_slab hp) _ _
  rw [hs,h₁,h₂,h₃,h₄,← B.flatW_apply σ θ v hp he a] at h₀
  simp only [h₅] at h₀
  refine (compD_apply B σ θ v hp he i a).trans (h₀.trans ?_)
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,Fin.sum_univ_three]
  change _ - _ - _ - _ + (B.flatFrame σ θ 0 p ![e a] * B.array p (0,0,i) * B.comp σ θ v 0 p +
    B.flatFrame σ θ 0 p ![e a] * B.array p (0,1,i) * B.comp σ θ v 1 p +
    B.flatFrame σ θ 0 p ![e a] * B.array p (0,2,i) * B.comp σ θ v 2 p +
    (B.flatFrame σ θ 1 p ![e a] * B.array p (1,0,i) * B.comp σ θ v 0 p +
    B.flatFrame σ θ 1 p ![e a] * B.array p (1,1,i) * B.comp σ θ v 1 p +
    B.flatFrame σ θ 1 p ![e a] * B.array p (1,2,i) * B.comp σ θ v 2 p) +
    (B.flatFrame σ θ 2 p ![e a] * B.array p (2,0,i) * B.comp σ θ v 0 p +
    B.flatFrame σ θ 2 p ![e a] * B.array p (2,1,i) * B.comp σ θ v 1 p +
    B.flatFrame σ θ 2 p ![e a] * B.array p (2,2,i) * B.comp σ θ v 2 p)) = _
  ring

end Frame

/-- The components of W are at most its length. -/
theorem comp_abs_le (hp : p.1 ∈ Icc 0 S) (l : Fin 3) :
    |B.comp σ θ v l p| ≤ B.datum.slab.length p (B.W σ θ v p) := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  change _ ≤ B.datum.slab.length p (B.W σ θ v p) ^ 2
  rw [← B.comp_square σ θ v hp]
  exact Finset.single_le_sum (f := fun m => B.comp σ θ v m p ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ l)

end Curvature.Optical.Alignment.Background
