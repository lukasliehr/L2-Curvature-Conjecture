import Curvature.Optical.Hodge.Analysis.Parts
import Curvature.Interpolation.Lower
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The Sobolev graph on an arbitrary smooth leaf

Definition 76.1 (`st:hodge:setting`), part (7). The two coordinates
of a graph element are area L² classes in the given orthonormal frame.
The closure of the classical graph is taken in their Hilbert sum.
Testing a limit against a compact smooth gradient-type section gives
the same adjoint identity. Such sections are dense for the locally
finite area measure, irrespective of its behaviour at infinity.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Setting
open Sharp (X)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Setting s E M) (ht : t ∈ Icc 0 s)

abbrev H0 (t : ℝ) (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) := Lp (Components 𝕜 r) 2 (H.area t)

abbrev G0 (t : ℝ) (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) := Lp (Gradient 𝕜 r) 2 (H.area t)

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

local notation "V" => Components 𝕜 r
local notation "W" => Gradient 𝕜 r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem grad_add {u v : X → V} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    H.grad ht (u + v) = H.grad ht u + H.grad ht v := by
  funext x
  apply PiLp.ext
  intro i
  change H.conn ht (u + v) x i = H.conn ht u x i + H.conn ht v x i
  rw [conn,conn,conn,fderiv_add (hu.differentiable (by simp) x)
    (hv.differentiable (by simp) x), add_apply, Pi.add_apply, Components.action_add]
  abel

theorem grad_smul {u : X → V} (hu : ContDiff ℝ ∞ u) (c : 𝕜) :
    H.grad ht (c • u) = c • H.grad ht u := by
  funext x
  apply PiLp.ext
  intro i
  change H.conn ht (c • u) x i = c • H.conn ht u x i
  rw [conn,conn,fderiv_const_smul (hu.differentiable (by simp) x), smul_apply, Pi.smul_apply,
    Components.action_smul, smul_sub]

def core (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) :
    Submodule 𝕜 (WithLp 2 (H.H0 t 𝕜 r × H.G0 t 𝕜 r)) where
  carrier := {z | ∃ u : X → Components 𝕜 r, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
    ⇑z.ofLp.1 =ᵐ[H.area t] u ∧ ⇑z.ofLp.2 =ᵐ[H.area t] H.grad ht u}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero _ _ _, ?_⟩
    have hz : H.grad ht (0 : X → Components 𝕜 r) = 0 := by
      funext x
      apply PiLp.ext
      intro i
      change H.conn ht (0 : X → Components 𝕜 r) x i = 0
      simp [conn]
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro z w ⟨u,hu,ku,eu,du⟩ ⟨v,hv,kv,ev,dv⟩
    refine ⟨u+v, hu.add hv, ku.add kv, ?_, ?_⟩
    · exact (Lp.coeFn_add z.ofLp.1 w.ofLp.1).trans (eu.add ev)
    · rw [H.grad_add ht hu hv]
      exact (Lp.coeFn_add z.ofLp.2 w.ofLp.2).trans (du.add dv)
  smul_mem' := by
    rintro c z ⟨u,hu,ku,eu,du⟩
    refine ⟨c • u, contDiff_const.smul hu, ku.smul_left, ?_, ?_⟩
    · refine (Lp.coeFn_smul c z.ofLp.1).trans ?_
      exact eu.mono fun _ he => congrArg (c • ·) he
    · rw [H.grad_smul ht hu c]
      refine (Lp.coeFn_smul c z.ofLp.2).trans ?_
      exact du.mono fun _ he => congrArg (c • ·) he

def graph (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) :
    Submodule 𝕜 (WithLp 2 (H.H0 t 𝕜 r × H.G0 t 𝕜 r)) :=
  (H.core ht 𝕜 r).topologicalClosure

instance graph_complete : CompleteSpace (H.graph ht 𝕜 r) := by
  unfold graph
  infer_instance

def include₁ (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) : H.graph ht 𝕜 r →L[𝕜] H.H0 t 𝕜 r :=
  (WithLp.fstL 2 𝕜 _ _).comp (H.graph ht 𝕜 r).subtypeL

def gradient₁ (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) : H.graph ht 𝕜 r →L[𝕜] H.G0 t 𝕜 r :=
  (WithLp.sndL 2 𝕜 _ _).comp (H.graph ht 𝕜 r).subtypeL

theorem graph_norm (u : H.graph ht 𝕜 r) :
    ‖u‖ ^ 2 = ‖H.include₁ ht 𝕜 r u‖ ^ 2 + ‖H.gradient₁ ht 𝕜 r u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

theorem core_parts {z : WithLp 2 (H.H0 t 𝕜 r × H.G0 t 𝕜 r)} (hz : z ∈ H.core ht 𝕜 r)
    {Z : X → W} (hZ : ContDiff ℝ ∞ Z) (hk : HasCompactSupport Z)
    {w : H.G0 t 𝕜 r} {d : H.H0 t 𝕜 r} (hw : ⇑w =ᵐ[H.area t] Z)
    (hd : ⇑d =ᵐ[H.area t] H.negTrace ht Z) :
    ⟪w,z.ofLp.2⟫_𝕜 = ⟪d,z.ofLp.1⟫_𝕜 := by
  obtain ⟨u,hu,_,he,hg⟩ := hz
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans ?_ ((H.parts ht hu hZ hk).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hw,hg] with x hx hy using congrArg₂ (inner 𝕜) hx hy
  · apply integral_congr_ae
    filter_upwards [hd,he] with x hx hy using congrArg₂ (inner 𝕜) hx.symm hy.symm

theorem graph_parts (u : H.graph ht 𝕜 r)
    {Z : X → W} (hZ : ContDiff ℝ ∞ Z) (hk : HasCompactSupport Z)
    {w : H.G0 t 𝕜 r} {d : H.H0 t 𝕜 r} (hw : ⇑w =ᵐ[H.area t] Z)
    (hd : ⇑d =ᵐ[H.area t] H.negTrace ht Z) :
    ⟪w,H.gradient₁ ht 𝕜 r u⟫_𝕜 = ⟪d,H.include₁ ht 𝕜 r u⟫_𝕜 := by
  let L : WithLp 2 (H.H0 t 𝕜 r × H.G0 t 𝕜 r) →L[𝕜] H.H0 t 𝕜 r := WithLp.fstL 2 𝕜 _ _
  let R : WithLp 2 (H.H0 t 𝕜 r × H.G0 t 𝕜 r) →L[𝕜] H.G0 t 𝕜 r := WithLp.sndL 2 𝕜 _ _
  have h : IsClosed {z | ⟪w,R z⟫_𝕜 = ⟪d,L z⟫_𝕜} :=
    isClosed_eq (continuous_const.inner R.continuous) (continuous_const.inner L.continuous)
  have hc : u.val ∈ closure (H.core ht 𝕜 r : Set _) := u.property
  refine closure_minimal ?_ h hc
  intro z hz
  exact H.core_parts ht hz hZ hk hw hd

theorem include₁_injective (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) :
    Function.Injective (H.include₁ ht 𝕜 r) := by
  letI := H.area_finite ht
  intro u v huv
  have hd : Dense {w : H.G0 t 𝕜 r | ∃ Z : X → Gradient 𝕜 r,
      ⇑w =ᵐ[H.area t] Z ∧ HasCompactSupport Z ∧ ContDiff ℝ ∞ Z} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have he : H.gradient₁ ht 𝕜 r u = H.gradient₁ ht 𝕜 r v := by
    apply ext_inner_left 𝕜
    intro w
    have ha : IsClosed {z | ⟪z,H.gradient₁ ht 𝕜 r u⟫_𝕜 = ⟪z,H.gradient₁ ht 𝕜 r v⟫_𝕜} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    refine closure_minimal ?_ ha (hd w)
    rintro w ⟨Z,hw,hk,hZ⟩
    have hm : MemLp (H.negTrace ht Z) 2 (H.area t) :=
      (H.negTrace_smooth ht hZ).continuous.memLp_of_hasCompactSupport (H.negTrace_compact ht hk)
    exact (H.graph_parts ht u hZ hk hw hm.coeFn_toLp).trans
      ((congrArg (fun x => ⟪hm.toLp _,x⟫_𝕜) huv).trans
        (H.graph_parts ht v hZ hk hw hm.coeFn_toLp).symm)
  exact Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext huv he))

def pair₁ (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) :
    Interpolation.Pair 𝕜 (H.H0 t 𝕜 r) (H.H0 t 𝕜 r) (H.graph ht 𝕜 r) :=
  Interpolation.inclusion (H.include₁ ht 𝕜 r).toLinearMap (H.include₁_injective ht 𝕜 r)

def HsSize (a : ℝ) (u : H.H0 t 𝕜 r) := (H.pair₁ ht 𝕜 r).size a u

theorem HsSize_zero {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {u : H.H0 t 𝕜 r}
    (hu : H.HsSize ht a u = 0) : u = 0 :=
  Interpolation.Pair.separated (H.include₁_injective ht 𝕜 r)
    (fun z => WithLp.norm_fst_le _ z.val) ha hu

end Curvature.Optical.Hodge.Setting
