import Curvature.Coulomb.TimeRecord.Record
import Curvature.Coulomb.TimeRecord.Window.Prefix
import Curvature.LowReference.TimeWindow.Between
import Curvature.NormalRecord.Potential
import Curvature.Strategy.NormalGraph.Parametrization
import Curvature.Strategy.Reference.Setting

/-!
# The regularity fields on the prefixes of a framed window

For `st:a20-reference-buffer:qualitative`. The labels of a normal product are constant on the normal
lines. So the labels of the initial leaf give the product back, and the restriction of the slab to
`[0,s]` has the same global label chart. The lapse, the leaf metrics and the frame of the restricted
product are the old ones on `[0,s] × ℝ³`. Hence both regularity fields restrict, with the potential
restricted to the cut, and for `s ≤ 1` they are the fields of the window regularity.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint)
open Harmonic (X)
open LowReference (arrayField spaceGradient_congr)
open Optical.Lapse (slab)
open Optical.Lapse.Labels (e_push framed metric_push push push_apply push_bijective slide)
open Strategy (Pair Slab)
open Strategy.NormalGraph (parametrization)
open Terminal (leafLabel)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

universe u
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)

/-- The labels of the initial leaf determine the normal product: with `Ψ x = F(0,x)` the normal
coordinates `(t,x) ↦ X(t,Ψ x)` are F. -/
theorem coords_initial {z : ChartPoint} (hz : z ∈ slab S.τ) :
    S.coords (leafLabel S P S.zero) z = F z := by
  have h := S.maximal.flow_unique (γ := fun r => F (r,z.2)) S.zero (leafLabel S P S.zero z.2) rfl
    ((parametrization P).path_regular z.2) (fun u hu => (parametrization P).path_velocity hu z.2)
    ⟨z.1,hz.1⟩
  exact (S.maximal.flow_apply S.zero ⟨z.1,hz.1⟩ (leafLabel S P S.zero z.2)).symm.trans h

section Restriction

variable {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) {F' : ℝ × X → (S.restrict h₀ hs).M}
  (P' : NormalLapse.Product (V := X) A₄ (S.restrict h₀ hs).g (S.restrict h₀ hs).J
    (S.restrict h₀ hs).t F') (hF : ∀ z ∈ slab s, S.inc h₀ hs (F' z) = F z)

include P' hF

/-- The differential of the label map commutes with the inclusion of the cut. -/
theorem inc_push {z : ChartPoint} (hz : z ∈ slab s) (v : ChartPoint) :
    (mfderiv A₄ A₄ (S.inc h₀ hs) (F' z)
      (push A₄ (S.restrict h₀ hs).g (S.restrict h₀ hs).t F' z v) : E₄) =
        push A₄ S.g S.t F z v := by
  have hn : (mfderiv A₄ A₄ (S.inc h₀ hs) (F' z) (normalVelocity A₄ (S.restrict h₀ hs).g
      (S.restrict h₀ hs).t (F' z)) : E₄) = normalVelocity A₄ S.g S.t (F z) :=
    ((S.cutting h₀ hs).normalVelocity S.metric S.maximal.slab.clock (F' z)).trans
      (congrArg (fun p => (normalVelocity A₄ S.g S.t p : E₄)) (hF z hz))
  have hl : (mfderiv A₄ A₄ (S.inc h₀ hs) (F' z) (slide A₄ F' z v.2) : E₄) = slide A₄ F z v.2 := by
    have he : NormalLapse.leaf F z.1 = S.inc h₀ hs ∘ NormalLapse.leaf F' z.1 :=
      funext fun x => (hF (z.1,x) ⟨hz.1,mem_univ _⟩).symm
    have hd := mfderiv_comp_apply z.2 ((S.inc_smooth h₀ hs).mdifferentiable (by simp) _)
      ((P'.leaf_smooth hz.1).mdifferentiable (by simp) z.2) v.2
    exact hd.symm.trans (congrArg (fun f : X → S.M => (mfderiv S₃ A₄ f z.2 v.2 : E₄)) he.symm)
  rw [push_apply,map_add,map_smul]
  exact congrArg₂ (· + ·) (congrArg (v.1 • ·) hn) hl

/-- The framed product of the cut is a prefix of the framed product of the slab. -/
theorem cut_prefix : Prefix (framed P S.setting) (framed P' (S.restrict h₀ hs).setting) where
  le := hs
  n z hz := (S.restrict_n h₀ hs (F' z)).trans (congrArg S.n (hF z hz))
  g z hz := by
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h₁ : ∀ B : Optical.Lapse.Fields s, B.g z v w = B.metric z (0,v) (0,w) := fun B => by
      rw [B.metric_apply]
      ring
    have h₂ : ∀ B : Optical.Lapse.Fields S.τ, B.g z v w = B.metric z (0,v) (0,w) := fun B => by
      rw [B.metric_apply]
      ring
    have h (p q : S.M) (hp : p = q) (a b a' b' : E₄) (ha : a = a') (hb : b = b') :
        S.g p a b = S.g q a' b' := by
      subst hp ha hb
      rfl
    have hz' : z ∈ slab S.τ := Strategy.Provisional.slab_subset hs hz
    rw [h₁,h₂]
    refine (metric_push P' hz (0,v) (0,w)).trans ((S.inc_metric h₀ hs (F' z) _ _).trans ?_)
    refine Eq.trans ?_ (metric_push P hz' (0,v) (0,w)).symm
    exact h _ _ (hF z hz) _ _ _ _ (inc_push S h₀ hs P' hF hz _) (inc_push S h₀ hs P' hF hz _)
  e μ z hz := by
    have hz' : z ∈ slab S.τ := Strategy.Provisional.slab_subset hs hz
    refine (push_bijective P hz').injective ?_
    refine Eq.trans ?_ (e_push (P := P) (C := S.setting) hz' μ).symm
    refine (inc_push S h₀ hs P' hF hz _).symm.trans ?_
    have he := e_push (P := P') (C := (S.restrict h₀ hs).setting) hz μ
    refine (congrArg (fun v => (mfderiv A₄ A₄ (S.inc h₀ hs) (F' z) v : E₄)) he).trans ?_
    refine (S.inc_frame h₀ hs μ (F' z)).trans ?_
    exact congrArg (fun p => (S.e μ p : E₄)) (hF z hz)

include P in
/-- Field (2) of the regularity record restricts to the cut, with the restricted potential. The wave
operator of the cut is the one of the slab, so the Cartesian gradient of `□V` restricts too. -/
theorem cut_record {V : Fin 3 × Pair → S.M → ℝ} (h : LabelRecord S P V) :
    LabelRecord (S.restrict h₀ hs) P' fun k => V k ∘ S.inc h₀ hs := by
  have p := cut_prefix S P h₀ hs P' hF
  let B := framed P S.setting
  let B' := framed P' (S.restrict h₀ hs).setting
  have h₁ (k : Pair) : EqOn (B'.pairs₀ k) (B.pairs₀ k) (slab s) := p.conn _ _ _
  have hd := B.d_smooth B.pairs₀_smooth
  have h₂ := p.d B.pairs₀_smooth h₁
  have ht (k : Pair) : ContDiffOn ℝ ∞ (B.dt B.pairs₀ k) (slab S.τ) :=
    ((B.pairs₀_smooth k).fderivWithin B.unique (by simp)).clm_apply B.T_smooth
  have h₃ := p.dt B.pairs₀_smooth h₁
  refine ⟨NormalRecord.restrict_potential h.potential h₀ hs,p.meet h.temporal h₁,
    p.meet h.gradient h₂,p.path h.second (p.d hd h₂),p.path h.time h₃,
    p.path h.time_gradient (p.d ht h₃),?_⟩
  refine lpPath_congr (lpPath_mono h.wave (Icc_subset_Icc_right hs)) fun t ht => funext fun x =>
    spaceGradient_congr (fun z hz => ?_) ⟨ht,mem_univ _⟩
  refine congrArg (WithLp.toLp 2) (funext fun k => ?_)
  have hb := congrFun (LowReference.TimeWindow.restrict_box S h₀ hs (h.potential.smooth k)) (F' z)
  exact (hb.trans (congrArg (S.setting.box (V k)) (hF z hz))).symm

end Restriction

section Labels

variable {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- The cut in the restricted labels has the label chart of the slab. -/
theorem cut_coords {z : ChartPoint} (hz : z ∈ slab s) :
    S.inc h₀ hs ((S.restrict h₀ hs).coords
      (S.restrictLabels (leafLabel S P S.zero) h₀ hs) z) = F z :=
  (S.restrict_coords (leafLabel S P S.zero) h₀ hs hz.1 z.2).trans
    (coords_initial S P (Strategy.Provisional.slab_subset hs hz))

/-- **Definition** `st:fm180-3:window-regularity` on the cut `[0,s]`, `0 < s ≤ min(τ,1)`, for a slab
over any interval on which the two records hold. The labels, the frame and the potential are the
restricted ones. -/
theorem window_regularity (hc : S.setting.Coulomb) {V : Fin 3 × Pair → S.M → ℝ}
    (h₁ : SpatialRecord (framed P S.setting)) (h₂ : LabelRecord S P V) (hs' : s ≤ 1) :
    WindowRegularity (S.restrict h₀ hs) (S.restrictLabels (leafLabel S P S.zero) h₀ hs)
      fun k => V k ∘ S.inc h₀ hs where
  time := hs'
  coulomb := Slab.coulomb_restrict h₀ hs hc
  spatial := (cut_prefix S P h₀ hs ((S.restrict h₀ hs).coords_product _)
    fun _ hz => cut_coords S P h₀ hs hz).spatial h₁
  temporal := (label_record_iff (S.restrict h₀ hs) _ _).mpr
    (cut_record S P h₀ hs ((S.restrict h₀ hs).coords_product _)
      (fun _ hz => cut_coords S P h₀ hs hz) h₂)

end Labels

end Curvature.Coulomb.TimeRecord
