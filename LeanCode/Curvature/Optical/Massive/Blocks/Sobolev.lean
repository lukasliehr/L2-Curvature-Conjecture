import Curvature.Optical.Massive.Blocks.Parts
import Curvature.Optical.Hodge.Operators.Core
import Curvature.Interpolation.Lower

/-!
# Area Sobolev spaces of the two blocks and their differentiated bundles

Definition `st:fd110-1:blocks` uses the graph and quadratic interpolation
conventions of `st:hodge:setting`(7). Compact integration proves that the
closed graph projects injectively onto area L². This construction needs
no global lower bound on the metric.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Block

open Sharp (X)
open Sobolev (Gradient)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (D : Block W) (P : Plane)

local notation "V" => Area P W
local notation "G" => Area P (Gradient 2 W)
local notation "Z" => WithLp 2 (V × G)

def compactGrad : Submodule ℂ Z where
  carrier := {z | ∃ u : X → W, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
    ⇑z.ofLp.1 =ᵐ[P.area] u ∧ ⇑z.ofLp.2 =ᵐ[P.area] D.grad P u}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero _ _ _, ?_⟩
    have hz : D.grad P (0 : X → W) = 0 := by
      funext x
      apply PiLp.ext
      intro i
      simp [grad_apply]
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro z w ⟨u,hu,ku,eu,du⟩ ⟨v,hv,kv,ev,dv⟩
    refine ⟨u+v, hu.add hv, ku.add kv, ?_, ?_⟩
    · exact (Lp.coeFn_add z.ofLp.1 w.ofLp.1).trans (eu.add ev)
    · rw [D.grad_add P hu hv]
      exact (Lp.coeFn_add z.ofLp.2 w.ofLp.2).trans (du.add dv)
  smul_mem' := by
    rintro c z ⟨u,hu,ku,eu,du⟩
    refine ⟨c • u, contDiff_const.smul hu, ku.smul_left, ?_, ?_⟩
    · exact (Lp.coeFn_smul c z.ofLp.1).trans (eu.mono fun _ he => congrArg (c • ·) he)
    · rw [D.grad_smul P hu c]
      exact (Lp.coeFn_smul c z.ofLp.2).trans (du.mono fun _ he => congrArg (c • ·) he)

def gradGraph : Submodule ℂ Z := (D.compactGrad P).topologicalClosure

instance gradGraph_complete [CompleteSpace W] : CompleteSpace (D.gradGraph P) := by
  unfold gradGraph
  infer_instance

def include₁ : D.gradGraph P →L[ℂ] V :=
  (WithLp.fstL 2 ℂ _ _).comp (D.gradGraph P).subtypeL

def gradient₁ : D.gradGraph P →L[ℂ] G :=
  (WithLp.sndL 2 ℂ _ _).comp (D.gradGraph P).subtypeL

theorem gradGraph_norm (u : D.gradGraph P) :
    ‖u‖ ^ 2 = ‖D.include₁ P u‖ ^ 2 + ‖D.gradient₁ P u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

theorem include₁_dense : DenseRange (D.include₁ P) := by
  have hd : Dense {w : V | ∃ u : X → W, ⇑w =ᵐ[P.area] u ∧ HasCompactSupport u ∧ ContDiff ℝ ∞ u} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine hd.mono ?_
  rintro w ⟨u,hw,hk,hu⟩
  have hg : MemLp (D.grad P u) 2 P.area :=
    (D.grad_smooth P hu).continuous.memLp_of_hasCompactSupport (D.grad_compact P hk)
  have hc : WithLp.toLp 2 (w,hg.toLp _) ∈ D.compactGrad P := ⟨u,hu,hk,hw,hg.coeFn_toLp⟩
  exact ⟨⟨_,subset_closure hc⟩,rfl⟩

variable (h : D.Metric)

include h in
theorem gradGraph_parts (u : D.gradGraph P)
    {Y : X → Gradient 2 W} (hY : ContDiff ℝ ∞ Y) (hk : HasCompactSupport Y)
    {w : G} {d : V} (hw : ⇑w =ᵐ[P.area] Y) (hd : ⇑d =ᵐ[P.area] D.negTrace P Y) :
    ⟪w,D.gradient₁ P u⟫_ℂ = ⟪d,D.include₁ P u⟫_ℂ := by
  let L : Z →L[ℂ] V := WithLp.fstL 2 ℂ _ _
  let R : Z →L[ℂ] G := WithLp.sndL 2 ℂ _ _
  have hs : IsClosed {z | ⟪w,R z⟫_ℂ = ⟪d,L z⟫_ℂ} :=
    isClosed_eq (continuous_const.inner R.continuous) (continuous_const.inner L.continuous)
  have hc : u.val ∈ closure (D.compactGrad P : Set _) := u.property
  refine closure_minimal ?_ hs hc
  rintro z ⟨v,hv,_,he,hg⟩
  change ⟪w,z.ofLp.2⟫_ℂ = ⟪d,z.ofLp.1⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((parts h P hv hY hk).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hw,hg] with x hx hy using congrArg₂ (inner ℂ) hx hy
  · apply integral_congr_ae
    filter_upwards [hd,he] with x hx hy using congrArg₂ (inner ℂ) hx.symm hy.symm

include h in
theorem include₁_injective : Function.Injective (D.include₁ P) := by
  intro u v huv
  have hd : Dense {w : G | ∃ Y : X → Gradient 2 W,
      ⇑w =ᵐ[P.area] Y ∧ HasCompactSupport Y ∧ ContDiff ℝ ∞ Y} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have he : D.gradient₁ P u = D.gradient₁ P v := by
    apply ext_inner_left ℂ
    intro w
    have ha : IsClosed {z | ⟪z,D.gradient₁ P u⟫_ℂ = ⟪z,D.gradient₁ P v⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    refine closure_minimal ?_ ha (hd w)
    rintro w ⟨Y,hw,hk,hY⟩
    have hm : MemLp (D.negTrace P Y) 2 P.area :=
      (negTrace_smooth (D := D) P hY).continuous.memLp_of_hasCompactSupport
        (negTrace_compact (D := D) P hk)
    exact (D.gradGraph_parts P h u hY hk hw hm.coeFn_toLp).trans
      ((congrArg (fun x => ⟪hm.toLp _,x⟫_ℂ) huv).trans
        (D.gradGraph_parts P h v hY hk hw hm.coeFn_toLp).symm)
  exact Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext huv he))

def H1 : Submodule ℂ V := (D.include₁ P).toLinearMap.range

include h in
theorem mem_H1 (u : V) : u ∈ D.H1 P ↔ ∃! v : D.gradGraph P, D.include₁ P v = u := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,rfl,fun _ e => D.include₁_injective P h e⟩
  rintro ⟨v,hv,_⟩
  exact ⟨v,hv⟩

def sobolevPair : Interpolation.Pair ℂ V V (D.gradGraph P) :=
  Interpolation.inclusion (D.include₁ P).toLinearMap (D.include₁_injective P h)

def Hs (a : ℝ) : Submodule ℂ V := (D.sobolevPair P h).finite a

def HsSize (a : ℝ) (u : V) := (D.sobolevPair P h).size a u

theorem mem_Hs (a : ℝ) (u : V) : u ∈ D.Hs P h a ↔ D.HsSize P h a u < ⊤ := by
  rw [Hs,Interpolation.Pair.mem_finite]
  exact and_iff_right (Interpolation.Pair.mem_inclusion (D.include₁_injective P h) u)

end Curvature.Optical.Massive.Block
