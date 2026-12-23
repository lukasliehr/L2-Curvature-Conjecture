import Curvature.Optical.MassiveShear.Coefficients.Normal

/-!
# The second form of the cuts as an array

For `st:fd116-1:coefficients`. In the Cartesian spatial slots
`χ(X,Y) = g(∇_{ΠX}N,ΠY)-k(ΠX,ΠY)` with the bounded screen projection `ΠX = X-g(X,N)N`. Hence `χ`
and its angular derivatives at a fixed position have order `3/2`, and their first spatial
derivatives have order `5/2`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open AngularGeometry.NormalSlab (cov_space metricIn_space space_time space_space side_unique)
open _root_.Curvature.Chart (Form koszul)
open PhaseSlab (covE theta_eq Γ_slice)
open Sharp (X)
open Slab (side)

namespace Symbol

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Box} {s : ℝ}

/-- Pullback of a form by arrays of order zero. -/
theorem pullback [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {A : ℝ × Space × X → Form E'}
    {L L' : ℝ × Space × X → E →L[ℝ] E'}
    (hA : Symbol B s A) (hL : Symbol B 0 L) (hL' : Symbol B 0 L') :
    Symbol B s fun z => (A z).bilinearComp (L z) (L' z) :=
  (((hA.clm_comp hL).flip.clm_comp hL').flip).cast (by ring)

/-- Every angular derivative at a fixed position has the order of the array. -/
theorem angular {u : ℝ × Space × X → F} (hu : Symbol B s u) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc 0 B.S, ∀ x, ∀ ϑ ∈ B.K,
      ‖iteratedFDeriv ℝ j (fun η => u (t,x,η)) ϑ‖ ≤ C * weight x ^ (-s) := by
  induction j generalizing F with
  | zero =>
    obtain ⟨C,h₀,hC⟩ := hu.value
    exact ⟨C,h₀,fun t ht x ϑ hϑ => by rw [norm_iteratedFDeriv_zero]; exact hC t ht x ϑ hϑ⟩
  | succ j ih =>
    obtain ⟨C,h₀,hC⟩ := ih hu.dθ
    refine ⟨C,h₀,fun t ht x ϑ hϑ => ?_⟩
    have he : fderiv ℝ (fun η => u (t,x,η)) =ᶠ[𝓝 ϑ] fun η => sθ u (t,x,η) := by
      filter_upwards [B.isOpen.mem_nhds (B.subset hϑ)] with η hη
      exact (hasFDerivAt_angle hu.smooth ht x hη).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hC t ht x ϑ hϑ

end Symbol

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The projection `ΠX = X-g(X,N)N` of slice vectors to the screen. -/
def projA (z : ℝ × Space × X) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space - ((G.metricA z).flip (G.normalA P z)).smulRight (G.normalA P z)

/-- The form `χ` in the Cartesian spatial slots. -/
def chiA (z : ℝ × Space × X) : Form Space :=
  (G.phase.jet (z.1,z.2.1) (P.ang z.2.2)).chi.bilinearComp (.inr ℝ ℝ Space) (.inr ℝ ℝ Space)

variable {G} {z : ℝ × Space × X}

theorem proj_space (z : ℝ × Space × X) (v : Space) :
    G.phase.proj (z.1,z.2.1) (P.ang z.2.2) (0,v) = (0,G.projA P z v) := by
  have h₁ : G.slab.metric (z.1,z.2.1) (0,v) (G.slab.T (z.1,z.2.1)) = 0 :=
    G.slab.space_time (z.1,z.2.1) _ v
  have h₂ : G.slab.metric (z.1,z.2.1) (0,v) (0,G.normalA P z) = G.metricA z v (G.normalA P z) :=
    G.slab.space_space (z.1,z.2.1) v _
  change ((0:ℝ),v) + G.slab.metric (z.1,z.2.1) (0,v) (G.slab.T (z.1,z.2.1)) •
    G.slab.T (z.1,z.2.1) - G.slab.metric (z.1,z.2.1) (0,v) (0,G.normalA P z) •
      ((0:ℝ),G.normalA P z) = _
  rw [h₁,h₂,zero_smul,add_zero,Prod.smul_mk,smul_zero,Prod.mk_sub_mk,sub_zero]
  rfl

section Exterior

variable (h : G.Exterior) (hc : G.Coordinates)
include h hc

/-- The slice connection of the normal in Cartesian coordinates. -/
theorem Exterior.covE_eq (hz : z ∈ (G.box P.toWindow).dom) (v : Space) :
    covE G.slab (z.1,z.2.1) (fun q => PhaseSlab.normal G.phase q (P.ang z.2.2)) (0,v) =
      G.shapeA P z v := by
  obtain ⟨t,x,ϑ⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  let n : ℝ × Space → Space := fun q => G.normalA P (q.1,q.2,ϑ)
  have hs : ContDiffOn ℝ ∞ n (side (Icc 0 S) Space) :=
    (h.normalA_zero P hc).smooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk
      contDiffOn_const)) fun q hq => ⟨hq.1,mem_univ _,hz.2.2⟩
  have hp : (t,x) ∈ side (Icc 0 S) Space := ⟨ht,mem_univ _⟩
  have hd := ((hs (t,x) hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₁ : HasFDerivWithinAt (fun q => ((0:ℝ),n q)) ((ContinuousLinearMap.inr ℝ ℝ Space).comp
      (fderivWithin ℝ n (side (Icc 0 S) Space) (t,x))) (side (Icc 0 S) Space) (t,x) :=
    (ContinuousLinearMap.inr ℝ ℝ Space).hasFDerivAt.comp_hasFDerivWithinAt _ hd
  have h₂ : fderivWithin ℝ n (side (Icc 0 S) Space) (t,x) (0,v) =
      sx (G.normalA P) (t,x,ϑ) v := by
    have h₃ : HasFDerivAt (fun y => n (t,y))
        ((fderivWithin ℝ n (side (Icc 0 S) Space) (t,x)).comp (.inr ℝ ℝ Space)) x :=
      hasFDerivWithinAt_univ.mp (hd.comp (f := fun y => (t,y)) (s := univ) x
        (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt fun y _ => ⟨ht,mem_univ _⟩)
    exact DFunLike.congr_fun (h₃.unique
      (Symbol.hasFDerivAt_position (h.normalA_zero P hc).smooth ht x hz.2.2)) v
  have h₄ : ((G.slab.metric (t,x)).inverse (koszul (fderivWithin ℝ G.slab.metric
      (side (Icc 0 S) Space) (t,x)) (0,v) (0,n (t,x)))).2 =
        _root_.Curvature.Chart.christoffel (G.metric t) x v (n (t,x)) := by
    have h₅ := Γ_slice G.slab (χ := chartAt Space x) (IsManifold.chart_mem_maximalAtlas x)
      (z := (t,x)) ⟨ht,mem_univ _⟩ v (n (t,x))
    have h₆ : Atlas.coefficients (chartAt Space x) (G.slab.h t) = G.metric t :=
      funext fun y => AngularGeometry.NormalSlab.coefficients_self (G.slab.h t) x y
    rw [h₆,AngularGeometry.NormalSlab.ΓIn,G.slab.metricIn_space] at h₅
    exact h₅
  have h₇ : UniqueDiffWithinAt ℝ (side (Icc 0 S) Space) (t,x) :=
    side_unique (Time.Domain.closedInterval G.pos) Space (t,x) hp
  change (G.slab.cov (t,x) (fun q => ((0:ℝ),n q)) (0,v)).2 = _
  rw [G.slab.cov_space]
  change (fderivWithin ℝ (fun q => ((0:ℝ),n q)) (side (Icc 0 S) Space) (t,x) (0,v)).2 +
    ((G.slab.metric (t,x)).inverse (koszul (fderivWithin ℝ G.slab.metric
      (side (Icc 0 S) Space) (t,x)) (0,v) (0,n (t,x)))).2 = _
  rw [h₁.fderivWithin h₇,h₄]
  change fderivWithin ℝ n (side (Icc 0 S) Space) (t,x) (0,v) + _ = _
  rw [h₂]
  rfl

/-- The formula `χ = g(∇_{Π·}N,Π·)-k(Π·,Π·)`. -/
theorem Exterior.chiA_eq (hz : z ∈ (G.box P.toWindow).dom) : G.chiA P z =
    ((G.metricA z).comp (G.shapeA P z) - G.secondA z).bilinearComp (G.projA P z)
      (G.projA P z) := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have h₁ := theta_eq G.phase (p := (z.1,z.2.1)) (θ := P.ang z.2.2) hz.1 (mem_univ _)
    ((0:ℝ),u) ((0:ℝ),v)
  rw [proj_space,proj_space,h.covE_eq P hc hz] at h₁
  have h₂ : (G.phase.jet (z.1,z.2.1) (P.ang z.2.2)).eta (0,u) (0,v) =
      G.secondA z (G.projA P z u) (G.projA P z v) := by
    change (G.phase.jet (z.1,z.2.1) (P.ang z.2.2)).k (G.phase.proj (z.1,z.2.1) (P.ang z.2.2) (0,u))
      (G.phase.proj (z.1,z.2.1) (P.ang z.2.2) (0,v)) = _
    rw [proj_space,proj_space]
    rfl
  have h₃ : (G.phase.jet (z.1,z.2.1) (P.ang z.2.2)).theta (0,u) (0,v) =
      G.chiA P z u v + (G.phase.jet (z.1,z.2.1) (P.ang z.2.2)).eta (0,u) (0,v) := rfl
  rw [h₂,h₁] at h₃
  exact (sub_eq_of_eq_add h₃).symm

theorem Exterior.projA_zero : Symbol (G.box P.toWindow) 0 (G.projA P) := by
  have h₁ := ((h.metric_zero P.toWindow).flip.clm_apply (h.normalA_zero P hc)).cast
    (s' := 0) (by norm_num)
  have h₂ := (h₁.bilinear (ContinuousLinearMap.smulRightL ℝ Space Space) (h.normalA_zero P hc)).cast
    (s' := 0) (by norm_num)
  exact (Symbol.constant _).sub h₂

/-- In Cartesian spatial slots `χ` has order `3/2`. -/
theorem Exterior.chiA : Symbol (G.box P.toWindow) (3/2) (G.chiA P) := by
  have h₁ := ((h.metric_zero P.toWindow).clm_comp (h.shapeA P hc)).cast (s' := 3/2) (by norm_num)
  exact ((h₁.sub (h.second P.toWindow)).pullback (h.projA_zero P hc) (h.projA_zero P hc)).congr
    fun z hz => h.chiA_eq P hc hz

end Exterior

end Geometry
end Curvature.Optical.MassiveShear
