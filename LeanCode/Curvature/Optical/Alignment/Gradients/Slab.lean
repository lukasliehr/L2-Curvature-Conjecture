import Curvature.Optical.Alignment.Gradients.Algebra
import Curvature.Optical.Alignment.NormalField
import Curvature.Optical.Alignment.Shear.Matrix
import Curvature.Optical.Buffer.Angular.SpatialRule

/-!
# The projected common frame on a slab

The coefficients `(ΠE_i)♭` and `N^i` of Lemma `st:fd115-3:gradients` for `S > 0`. The second form of
the sections in the slice is `g(∇_XN,Y) = χ(X,Y) + k_P(X,Y)`, and `g(∇_XN,N) = 0`. The product rule
gives `∇̸_X(ΠE_i) = Π∇_XE_i - N^i∇_XN` and `XN^i = g(∇_XN,E_i) + g(N,∇_XE_i)`. Hence both
derivatives are at most `|A| + |χ + k_P|` on every section.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (ScreenFrame metric_slice)
open Strategy.Provisional

variable {Λ S : ℝ}

/-- The covariant derivative depends only on the values of the field on the slab. -/
theorem cov_on_slab {J : Time.Domain} {D : NormalSlab J Space Space} {Y Z : Event → Event}
    {p : Event} (h : ∀ q : Event, q.1 ∈ J.carrier → Y q = Z q) (hp : p.1 ∈ J.carrier) :
    D.cov p Y = D.cov p Z := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [D.cov_space,D.cov_space,h p hp,
    fderivWithin_congr (fun q (hq : q ∈ Slab.side J.carrier Space) => h q hq.1) (h p hp)]

namespace Background
variable (B : Background Λ S) (σ : Sign) (θ : Sphere) {p : Event}

/-- The covector field `(ΠE_i)♭`. -/
def flatFrame (i : Fin 3) : SlotField 1 := fun p => one (B.datum.slab.metric p
  ((B.datum.phase σ).proj p θ ((0:ℝ),(B.frame p i.succ).2)))

/-- The section differential `d_PN^i`. -/
def normalD (i : Fin 3) : SlotField 1 := fun p =>
  one ((B.datum.phase σ).gradP θ (B.normalComp σ θ i) p)

/-- The common frame as spatial vectors at a point. -/
def legs (p : Event) (j : Fin 3) : Space := (B.frame p j.succ).2

/-- The spatial connection array at a point. -/
def array (p : Event) (I : Fin 3 × Fin 3 × Fin 3) : ℝ := spatialArray B.toFields I p

/-- The second form `θ = χ + k_P` of the sections in the slice. -/
def bend (p X Y : Event) : ℝ :=
  chiField B.datum σ θ p ![X,Y] + secondField B.datum σ θ p ![X,Y]

theorem legs_smooth (i : Fin 3) : SmoothVector B.times fun q => ((0:ℝ),(B.frame q i.succ).2) :=
  smoothVector_space (contDiffOn_const.prodMk (B.frame_smooth i.succ).snd)

theorem flatFrame_tensor (i : Fin 3) : (B.datum.phase σ).ScreenTensor θ (B.flatFrame σ θ i) where
  smooth := flat_tensor_smooth (Buffer.screen_spatial (B.datum.phase σ) θ (B.legs_smooth i)).smooth
  screen p hp := ContinuousMultilinearMap.ext fun m =>
    ((B.datum.phase σ).laws (p := p) hp (mem_univ θ)).proj_pair _ (m 0)

section Point
variable (hp : p.1 ∈ Icc 0 S)
include hp

theorem legs_ortho (i l : Fin 3) : B.g p (B.legs p i) (B.legs p l) = if i = l then 1 else 0 :=
  B.spatial_ortho (mem_slab hp) i l

/-- The derivative of the common frame, paired with a spatial vector. -/
theorem spin_pair (i : Fin 3) (u w : Space) : B.datum.slab.metric p
    (B.datum.slab.cov p (fun q => ((0:ℝ),(B.frame q i.succ).2)) (0,u)) (0,w) =
      spin (B.g p) (B.legs p) (B.array p) i u w := by
  have hz := mem_slab hp
  have hc (j l : Fin 3) : B.datum.slab.metric p
      (B.datum.slab.cov p (fun q => B.frame q i.succ) (B.frame p j.succ)) (B.frame p l.succ) =
        B.array p (j,l,i) := by
    refine Eq.trans ?_ (B.conn_eq hz j.succ l.succ i.succ).symm
    exact congrArg (fun a : ℝ × Space →L[ℝ] ℝ × Space =>
      B.metric p (a (B.frame p j.succ)) (B.frame p l.succ)) (B.product_cov p _)
  have hs : B.datum.slab.cov p (fun q => ((0:ℝ),(B.frame q i.succ).2)) =
      B.datum.slab.cov p fun q => B.frame q i.succ :=
    cov_on_slab (fun q hq => (B.frame_succ (mem_slab hq) i).symm) hp
  rw [hs]
  conv_lhs => rw [spatial_expand B hp u,map_sum,map_sum,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,smul_apply,smul_eq_mul]
  conv_lhs => rw [spatial_expand B hp w,map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,smul_eq_mul,hc j l]
  change _ * (_ * _) = B.g p u (B.frame p j.succ).2 * _ * B.g p w (B.frame p l.succ).2
  ring

/-- The second form of the sections, `g(∇_XN,Y) = χ(X,Y) + k_P(X,Y)`. -/
theorem normal_pair {X Y : Event} (hX : (B.datum.phase σ).proj p θ X = X)
    (hY : (B.datum.phase σ).proj p θ Y = Y) : B.datum.slab.metric p
      (B.datum.slab.cov p (fun q => (B.datum.phase σ).N q θ) X) Y = B.bend σ θ p X Y := by
  have h : B.bend σ θ p X Y = B.datum.slab.metric p (((B.datum.phase σ).jet p θ).DL
      ((B.datum.phase σ).proj p θ X)) ((B.datum.phase σ).proj p θ Y) +
        -B.datum.slab.metric p (((B.datum.phase σ).jet p θ).DT ((B.datum.phase σ).proj p θ X))
          ((B.datum.phase σ).proj p θ Y) := rfl
  rw [h,hX,hY,Buffer.cov_normal (B.datum.phase σ) θ hp,sub_apply,map_sub,sub_apply,sub_eq_add_neg]

/-- The derivative of the unit normal is orthogonal to it. -/
theorem normal_unit (X : Event) : B.datum.slab.metric p
    (B.datum.slab.cov p (fun q => (B.datum.phase σ).N q θ) X) ((B.datum.phase σ).N p θ) = 0 := by
  have hl := (B.datum.phase σ).laws (p := p) hp (mem_univ θ)
  have h₁ := hl.DL_L X
  have h₂ := hl.DL_T X
  have h₃ : ((B.datum.phase σ).jet p θ).k X ((B.datum.phase σ).jet p θ).N =
      -((B.datum.phase σ).jet p θ).g (((B.datum.phase σ).jet p θ).DT X)
        ((B.datum.phase σ).jet p θ).N := rfl
  rw [Jet.L,map_add,h₂,h₃] at h₁
  rw [Buffer.cov_normal (B.datum.phase σ) θ hp,sub_apply,map_sub,sub_apply]
  change ((B.datum.phase σ).jet p θ).g (((B.datum.phase σ).jet p θ).DL X)
    ((B.datum.phase σ).jet p θ).N - ((B.datum.phase σ).jet p θ).g
      (((B.datum.phase σ).jet p θ).DT X) ((B.datum.phase σ).jet p θ).N = 0
  linarith

theorem normal_slot (i : Fin 3) : B.datum.slab.slice p (B.frame p i.succ).2
    (PhaseSlab.normal (B.datum.phase σ) p θ) = B.normalComp σ θ i p := by
  have h : PhaseSlab.normal (B.datum.phase σ) p θ = B.datum.V σ p θ :=
    congrArg Prod.snd (B.datum.phase_N hp)
  rw [h]
  exact B.symmetric p (mem_slab hp) _ _

theorem normalComp_metric (i : Fin 3) : B.datum.slab.metric p ((B.datum.phase σ).N p θ)
    ((0:ℝ),(B.frame p i.succ).2) = B.normalComp σ θ i p := by
  rw [B.datum.phase_N hp]
  refine (metric_slice _ _ _).trans ?_
  change _ * 0 * 0 + B.normalComp σ θ i p = _
  rw [mul_zero,zero_add]

theorem normal_square : B.g p (B.datum.V σ p θ) (B.datum.V σ p θ) = 1 := B.datum.V_unit hp

/-- The components of the unit normal are at most one. -/
theorem normalComp_le (i : Fin 3) : |B.normalComp σ θ i p| ≤ 1 := by
  refine (sq_le_one_iff_abs_le_one _).mp ?_
  rw [← B.normal_square σ θ hp,← parseval_frame (B.legs_ortho hp)]
  exact Finset.single_le_sum (f := fun m => B.g p (B.datum.V σ p θ) (B.legs p m) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Point

theorem normalComp_smooth (i : Fin 3) :
    ContDiffOn ℝ ∞ (B.normalComp σ θ i) (Lapse.slab S) :=
  (((Lapse.Framed.regular B.smooth_g).clm_apply
    (Buffer.vector_contDiff (Buffer.smooth_N (B.datum.phase σ) θ)).snd).clm_apply
    (B.frame_smooth i.succ).snd).congr fun q hq =>
      congrArg (fun w : Space => B.g q w (B.frame q i.succ).2)
        (congrArg Prod.snd (B.datum.phase_N hq.1)).symm

section Frame
variable (hp : p.1 ∈ Icc 0 S) {e : Fin 2 → ℝ × Space} (he : ScreenFrame (B.datum.phase σ) p θ e)
include hp he

/-- The section derivative of `ΠE_i` in a screen frame. -/
theorem nabla_flatFrame (i : Fin 3) (a b : Fin 2) :
    (B.datum.phase σ).nabla θ (B.flatFrame σ θ i) p ![e a,e b] =
      spin (B.g p) (B.legs p) (B.array p) i (e a).2 (e b).2 -
        B.normalComp σ θ i p * B.bend σ θ p (e a) (e b) := by
  let P := B.datum.phase σ
  have hl := P.laws (p := p) hp (mem_univ θ)
  have ha : P.proj p θ (e a) = e a := PhaseSlab.proj_of_mem _ (he.mem a)
  have hb : P.proj p θ (e b) = e b := PhaseSlab.proj_of_mem _ (he.mem b)
  have h₁ : P.nabla θ (B.flatFrame σ θ i) p ![e a,e b] = B.datum.slab.metric p
      (B.datum.slab.cov p (fun q => P.proj q θ ((0:ℝ),(B.frame q i.succ).2)) (e a))
        (P.proj p θ (e b)) := by
    have ht : Fin.tail ![e a,e b] = fun _ : Fin 1 => e b := funext fun i => by
      fin_cases i
      rfl
    rw [PositivePhase.nabla_apply,ht]
    change P.DP θ (B.flatFrame σ θ i) p (P.proj p θ (e a)) (fun _ => e b) = _
    rw [ha,PositivePhase.DP,pull_apply,
      B.datum.slab.covT_congr (B.flatFrame_tensor σ θ i).screen hp]
    exact flat_tensor_cov (Buffer.screen_spatial P θ (B.legs_smooth i)).smooth hp (e a) _
  rw [h₁]
  refine (hl.proj_symm _ _).symm.trans ?_
  change B.datum.slab.metric p (P.proj p θ _) (e b) = _
  rw [Buffer.proj_cov_spatial P θ (B.legs_smooth i) hp (e a)]
  refine (hl.proj_symm _ _).trans ?_
  change B.datum.slab.metric p _ (P.proj p θ (e b)) = _
  rw [hb,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,B.normal_slot σ θ hp,
    B.normal_pair σ θ hp ha hb]
  congr 1
  conv_lhs => rw [screen_spatial B σ θ hp he a,screen_spatial B σ θ hp he b]
  exact B.spin_pair hp i _ _

/-- The section derivative of `N^i` in a screen frame. -/
theorem normalD_apply (i : Fin 3) (a : Fin 2) : B.normalD σ θ i p ![e a] =
    ∑ b, B.g p (B.legs p i) (e b).2 * B.bend σ θ p (e a) (e b) +
      spin (B.g p) (B.legs p) (B.array p) i (e a).2 (B.datum.V σ p θ) := by
  let P := B.datum.phase σ
  have hl := P.laws (p := p) hp (mem_univ θ)
  have hs : P.ScreenPair p θ e :=
    ⟨fun i => ⟨(hl.symm _ _).trans (he.mem i).1,(hl.symm _ _).trans (he.mem i).2⟩,he.ortho⟩
  have hf (a : Fin 2) : P.proj p θ (e a) = e a := PhaseSlab.proj_of_mem _ (he.mem a)
  have h₀ : B.normalD σ θ i p ![e a] = diff B.times (fun q => B.datum.slab.metric q (P.N q θ)
      ((0:ℝ),(B.frame q i.succ).2)) p (e a) := by
    change diff B.times (B.normalComp σ θ i) p (P.proj p θ (e a)) = _
    rw [hf a]
    exact DFunLike.congr_fun (fderivWithin_congr (fun (q : Event) (hq : q ∈ Lapse.slab S) =>
      (B.normalComp_metric σ θ hq.1 i).symm) (B.normalComp_metric σ θ hp i).symm) _
  have h₁ := metric_rule B.datum.slab (Buffer.smooth_N P θ) (B.legs_smooth i) hp (e a)
  rw [h₀]
  refine h₁.trans ?_
  let Y := B.datum.slab.cov p (fun q => P.N q θ) (e a)
  have hE : ((0:ℝ),(B.frame p i.succ).2) = P.proj p θ ((0:ℝ),(B.frame p i.succ).2) +
      B.normalComp σ θ i p • P.N p θ := by
    rw [Buffer.proj_spatial P θ (fun q => (B.frame q i.succ).2) p,B.normal_slot σ θ hp,
      sub_add_cancel]
  have h₂ : B.datum.slab.metric p Y ((0:ℝ),(B.frame p i.succ).2) =
      ∑ b, B.g p (B.legs p i) (e b).2 * B.bend σ θ p (e a) (e b) := by
    rw [hE,map_add,map_smul,B.normal_unit σ θ hp,smul_zero,add_zero,hs.proj hp (mem_univ θ),
      map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul,smul_eq_mul,B.normal_pair σ θ hp (hf a) (hf b)]
    congr 1
    rw [screen_spatial B σ θ hp he b]
    refine (metric_slice _ _ _).trans ?_
    change _ * 0 * 0 + _ = _
    rw [mul_zero,zero_add]
    rfl
  have h₃ : B.datum.slab.metric p (P.N p θ) (B.datum.slab.cov p
      (fun q => ((0:ℝ),(B.frame q i.succ).2)) (e a)) =
        spin (B.g p) (B.legs p) (B.array p) i (e a).2 (B.datum.V σ p θ) := by
    refine (hl.symm _ _).trans ?_
    change B.datum.slab.metric p (B.datum.slab.cov p _ (e a)) (P.N p θ) = _
    rw [B.datum.phase_N hp]
    conv_lhs => rw [screen_spatial B σ θ hp he a]
    exact B.spin_pair hp i _ _
  exact congrArg₂ (· + ·) h₂ h₃

/-! ### Pointwise bounds -/

theorem flatFrame_apply (i : Fin 3) (a : Fin 2) :
    B.flatFrame σ θ i p ![e a] = B.g p (B.legs p i) (e a).2 := by
  have hl := (B.datum.phase σ).laws (p := p) hp (mem_univ θ)
  refine (hl.proj_symm _ _).trans ?_
  change B.datum.slab.metric p _ ((B.datum.phase σ).proj p θ (e a)) = _
  rw [PhaseSlab.proj_of_mem _ (he.mem a),screen_spatial B σ θ hp he a]
  refine (metric_slice _ _ _).trans ?_
  change _ * 0 * 0 + _ = _
  rw [mul_zero,zero_add]
  rfl

theorem legs_screen_le (i : Fin 3) : ∑ b, B.g p (B.legs p i) (e b).2 ^ 2 ≤ 1 := by
  refine (covector_bessel (B.legs_ortho hp) (B.symmetric p (mem_slab hp))
    (fun u => PhaseSlab.slice_nonneg (D := B.datum.slab) hp u)
      (screen_ortho B σ θ hp he) (B.g p (B.legs p i))).trans ?_
  rw [parseval_frame (B.legs_ortho hp),B.legs_ortho hp,if_pos rfl]

/-- The length of `ΠE_i` is at most one. -/
theorem flatFrame_le (i : Fin 3) : frameLength e (B.flatFrame σ θ i p) ≤ 1 := by
  rw [frameLength_single]
  simp only [B.flatFrame_apply σ θ hp he]
  exact Real.sqrt_le_one.mpr (B.legs_screen_le σ θ hp he i)

omit hp he in
/-- The length of `χ + k_P` in the screen frame. -/
theorem bend_le : √(∑ a, ∑ b, B.bend σ θ p (e a) (e b) ^ 2) ≤
    frameLength e (chiField B.datum σ θ p) + frameLength e (secondField B.datum σ θ p) := by
  rw [frameLength_pair,frameLength_pair]
  exact pair_add _ _

theorem nabla_flatFrame_le (i : Fin 3) :
    frameLength e ((B.datum.phase σ).nabla θ (B.flatFrame σ θ i) p) ≤
      √(∑ I, B.array p I ^ 2) + (frameLength e (chiField B.datum σ θ p) +
        frameLength e (secondField B.datum σ θ p)) := by
  rw [frameLength_pair]
  simp only [B.nabla_flatFrame σ θ hp he]
  refine (flat_rows_le (B.legs_ortho hp) (B.symmetric p (mem_slab hp))
    (fun u => PhaseSlab.slice_nonneg (D := B.datum.slab) hp u) (screen_ortho B σ θ hp he)
      (B.array p) i ?_).trans (add_le_add le_rfl (B.bend_le σ θ))
  exact B.normalComp_le σ θ hp i

theorem normalD_le (i : Fin 3) : frameLength e (B.normalD σ θ i p) ≤
    √(∑ I, B.array p I ^ 2) + (frameLength e (chiField B.datum σ θ p) +
      frameLength e (secondField B.datum σ θ p)) := by
  rw [frameLength_single]
  simp only [B.normalD_apply σ θ hp he]
  exact (normal_rows_le (B.legs_ortho hp) (B.symmetric p (mem_slab hp))
    (fun u => PhaseSlab.slice_nonneg (D := B.datum.slab) hp u) (screen_ortho B σ θ hp he)
      (B.array p) i (B.normal_square σ θ hp).le (B.legs_screen_le σ θ hp he i)).trans
        (add_le_add le_rfl (B.bend_le σ θ))

end Frame
end Background
end Curvature.Optical.Alignment
