import Curvature.Registration.StripData.Geometry

/-!
# Graphs and transported patches of a registered comparison

Definition 125.10 (`st:fd188-1:strip-data`). The graph normal is
the image of the rescaled physical normal under the inverse isometry.
Both retained graphs lie in the stated patch of the original lower
fibre by the same displacement assertion.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.StripData
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

variable {K v₀ η : ℝ} {W : StripWindow K v₀} {p : FamilyParameters}
    {c : Choices} {s : Setup c} {D : ReferenceData s}
    {B : SignedWitness true p.M η} {q : W.Original W.b} {ψ : StripCap W B.R}
    (Z : StripData W p D B q ψ)

theorem region_subset : Z.Ω ⊆ Z.domain := by
  intro z hz
  have ht : 0 ≤ z.1 + FamilyParameters.C * W.d := by linarith [hz.1]
  have hr : p.radius W.d z.1 ≤ p.R₁ := sub_le_self _ (mul_nonneg p.cb_pos.le ht)
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := p.radii
  exact ⟨(hz.2.2.trans hr).trans_lt (h₁.trans (h₂.trans h₃)),hz.2.1⟩

theorem future_iff {z : Model} (hz : z ∈ Z.domain) (u : Model) :
    W.slab.slab.orientation.future (Z.embedding.Φ z)
      (mfderivWithin D₄ A Z.embedding.Φ Z.domain z u) ↔
    B.R.C.orientation.future (B.R.Y z) (mfderivWithin D₄ A B.R.Y Z.domain z u) := by
  let y := Z.embedding.Φ z
  let v := mfderivWithin D₄ A Z.embedding.Φ Z.domain z u
  have hm := Z.embedding.maps hz
  have h : W.slab.slab.orientation.future y v ↔ B.R.C.orientation.future (Z.embedding.Ψ y)
      (mfderiv A A Z.embedding.Ψ y v) := by
    refine ⟨Z.embedding.future y hm v,fun hv => ?_⟩
    have H := (B.R.slab.future_iff _ _).mp
      (Z.embedding.future y hm _ (W.slab.slab.normal_future y))
    have ht := (B.R.slab.slab.clock_cone_iff_dt_pos _).mp H.2
    have hf := (B.R.slab.slab.clock_cone_iff_reference H.1 ht _).mp
      ((B.R.slab.future_iff _ _).mp hv)
    apply (W.slab.slab.clock_cone_iff_reference (W.slab.slab.normal_future y).1
      (W.slab.slab.normal_dt_pos y) v).mpr
    exact ⟨(Z.embedding.isometry.metric y hm v v).trans_lt hf.1,
      (Z.embedding.isometry.metric y hm v _).trans_lt hf.2⟩
  refine h.trans ?_
  unfold y v
  rw [Z.differential hz,Z.embedding.inverse z hz]

theorem graph_smooth : ContMDiffOn S A ∞ Z.embedding.graphMap (ball 0 p.R₂) :=
  Z.embedding.smooth.comp
    (contMDiffOn_iff_contDiffOn.mpr (Z.height_smooth.prodMk contDiffOn_id))
    (fun _ hx => Z.graph_mem (mem_ball_zero_iff.mp hx))

theorem graph_normal {x : X} (hx : ‖x‖ < p.R₂) :
    let y := Z.embedding.graphMap x
    let T := Z.embedding.T₀ x
    B.R.g (Z.embedding.Ψ y) T T = -1 ∧
    B.R.C.orientation.future (Z.embedding.Ψ y) T ∧
    (∀ v : X, B.R.g (Z.embedding.Ψ y) T
      (mfderiv S A (Z.embedding.Ψ ∘ Z.embedding.graphMap) x v) = 0) ∧
    -B.R.g (Z.embedding.Ψ y) T (B.R.T (Z.embedding.Ψ y)) ≤ 5/4 := by
  intro y T
  have hm : y ∈ Z.embedding.O := Z.embedding.maps (Z.graph_mem hx)
  refine ⟨(Z.embedding.isometry.metric y hm _ _).symm.trans (normal_unit (W.slab.timelike y)),
    Z.embedding.future y hm _ (W.slab.slab.normal_future y),?_,Z.tilt x hx⟩
  intro v
  have hn := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)
  have hd := (Z.graph_smooth.contMDiffAt hn).mdifferentiableAt (by simp)
  have he : W.clock ∘ Z.embedding.graphMap =ᶠ[𝓝 x] fun _ => -W.d :=
    (isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hx)).mono fun _ hz =>
      (Z.embedding.past _ (Z.graph_mem (mem_ball_zero_iff.mp hz))).mpr rfl
  have ht := he.mfderiv_eq (I := S) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ (W.slab.clock.mdifferentiable _) hd,mfderiv_const] at ht
  rw [mfderiv_comp_apply (f := Z.embedding.graphMap) x (Z.embedding.isometry.differentiable hm) hd]
  exact (Z.embedding.isometry.metric y hm _ _).symm.trans
    (W.slab.metric.normal_orthogonal (DFunLike.congr_fun ht v))

theorem graph_metric {x : X} (hx : ‖x‖ < p.R₂) (v w : X) :
    inducedField S A (Z.embedding.Ψ ∘ Z.embedding.graphMap) B.R.g x v w =
      Z.embedding.graphMetric x v w := by
  have hd := (Z.graph_smooth.contMDiffAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr hx))).mdifferentiableAt (by simp)
  have hm := Z.embedding.maps (Z.graph_mem hx)
  rw [inducedField_apply,mfderiv_comp (f := Z.embedding.graphMap) x (Z.embedding.isometry.differentiable hm) hd]
  exact (Z.embedding.isometry.metric _ hm _ _).symm

theorem upper_patch : Z.pb '' ball (0:X) p.R₂ = Z.outer := rfl

theorem U_graph (r : ℝ) (hr : r ≤ p.RV) : Z.pa '' ball (0:X) r ⊆ Z.U := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he,_⟩ := Z.displacement x ((mem_ball_zero_iff.mp hx).trans_le hr)
  exact ⟨y,mem_ball_zero_iff.mpr hy,he.symm⟩

theorem graphs :
    Z.ΓU ⊆ Z.domain ∧ Z.ΓV ⊆ Z.domain ∧
      Z.pa '' ball 0 p.RU ⊆ Z.U ∧ Z.pa '' ball 0 p.RV ⊆ Z.U := by
  obtain ⟨_,_,_,hu,hv,_⟩ := p.radii
  refine ⟨?_,?_,Z.U_graph _ hu.le,Z.U_graph _ le_rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Z.graph_mem ((mem_ball_zero_iff.mp hx).trans (hu.trans hv))
  · rintro _ ⟨x,hx,rfl⟩
    exact Z.graph_mem ((mem_ball_zero_iff.mp hx).trans hv)

theorem speed (y : B.R.M) (V : TangentSpace A y)
    (hv : V = 0 ∨ Causal.Future A B.R.g B.R.T y V) :
    ‖mvfderiv A B.R.P y V‖ ≤ p.C₀ * mvfderiv A B.R.τ y V :=
  B.R.causal_speed p (B.comparable rfl) y V hv

end Curvature.Registration.StripData
