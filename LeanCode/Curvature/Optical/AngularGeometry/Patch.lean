import Curvature.Geometry.Christoffel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Angular and spacetime derivatives in one product chart

For `st:fm114-1:angular-product` and part (2) of
`st:first-angular:broad-transfer:background`. Spacetime derivatives are taken
within the slab `S`, so that an included time cap is a point like any other. The
angle ranges over an open set of a normed space and `dot` is the derivative in a
fixed direction. Both derivatives commute since the second differential within a
set of unique differentiability is symmetric at limits of interior points.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

/-- A relatively open part `S ∩ U` of a slab `S`, with an open set of angles. -/
structure Patch (V Θ : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] where
  S : Set V
  U : Set V
  Ξ : Set Θ
  unique : UniqueDiffOn ℝ S
  dense : S ⊆ closure (interior S)
  openU : IsOpen U
  openΞ : IsOpen Ξ

variable {V Θ F G H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The angular derivative at a fixed spacetime point, in the direction `ϑ`. -/
def dot (ϑ : Θ) (f : V × Θ → F) (q : V × Θ) : F := fderiv ℝ (fun ξ => f (q.1,ξ)) q.2 ϑ

namespace Patch

variable (P : Patch V Θ)

def K : Set V := P.S ∩ P.U
def R : Set (V × Θ) := P.K ×ˢ P.Ξ

/-- Joint smoothness in the spacetime point and the angle, up to the caps. -/
def Smooth (f : V × Θ → F) : Prop := ContDiffOn ℝ ∞ f P.R

/-- The spacetime differential within the slab at a fixed angle. -/
def D (f : V × Θ → F) (q : V × Θ) : V →L[ℝ] F := fderivWithin ℝ (fun z => f (z,q.2)) P.S q.1

theorem uniqueK : UniqueDiffOn ℝ P.K := P.unique.inter P.openU

theorem uniqueR : UniqueDiffOn ℝ P.R := P.uniqueK.prod P.openΞ.uniqueDiffOn

variable {P} {f f' : V × Θ → F} {h : V × Θ → G} {q : V × Θ} (ϑ : Θ)

theorem nhdsK (hq : q ∈ P.R) : P.K ∈ 𝓝[P.S] q.1 :=
  inter_mem_nhdsWithin _ (P.openU.mem_nhds hq.1.2)

theorem closureR (hq : q ∈ P.R) : q ∈ closure (interior P.R) := by
  rw [R,interior_prod_eq,closure_prod_eq,P.openΞ.interior_eq]
  refine ⟨?_,subset_closure hq.2⟩
  rw [K,interior_inter,P.openU.interior_eq]
  exact P.openU.closure_inter ⟨P.dense hq.1.1,hq.1.2⟩

theorem Smooth.total (hf : P.Smooth f) (hq : q ∈ P.R) :
    HasFDerivWithinAt f (fderivWithin ℝ f P.R q) P.R q :=
  (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt

theorem Smooth.has (hf : P.Smooth f) (hq : q ∈ P.R) :
    HasFDerivWithinAt (fun z => f (z,q.2))
      ((fderivWithin ℝ f P.R q).comp (ContinuousLinearMap.inl ℝ V Θ)) P.S q.1 := by
  have h := (hf.total hq).comp (f := fun z => (z,q.2)) q.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2).hasFDerivWithinAt (s := P.K) (fun z hz => ⟨hz,hq.2⟩)
  exact h.mono_of_mem_nhdsWithin (nhdsK hq)

theorem Smooth.D_eq (hf : P.Smooth f) (hq : q ∈ P.R) :
    P.D f q = (fderivWithin ℝ f P.R q).comp (ContinuousLinearMap.inl ℝ V Θ) :=
  (hf.has hq).fderivWithin (P.unique _ hq.1.1)

/-- The spacetime derivative rule, for use with the one-sided product rules. -/
theorem Smooth.hasD (hf : P.Smooth f) (hq : q ∈ P.R) :
    HasFDerivWithinAt (fun z => f (z,q.2)) (P.D f q) P.S q.1 :=
  hf.D_eq hq ▸ hf.has hq

theorem Smooth.angle (hf : P.Smooth f) (hq : q ∈ P.R) :
    HasFDerivAt (fun ξ => f (q.1,ξ))
      ((fderivWithin ℝ f P.R q).comp (ContinuousLinearMap.inr ℝ V Θ)) q.2 := by
  have h := (hf.total hq).comp (f := fun ξ => (q.1,ξ)) q.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2).hasFDerivWithinAt (s := P.Ξ) (fun z hz => ⟨hq.1,hz⟩)
  exact h.hasFDerivAt (P.openΞ.mem_nhds hq.2)

theorem Smooth.dot_eq (hf : P.Smooth f) (hq : q ∈ P.R) :
    dot ϑ f q = fderivWithin ℝ f P.R q (0,ϑ) := by
  rw [dot,(hf.angle hq).fderiv]
  rfl

/-- The angular derivative rule on the straight segment through the angle. -/
theorem Smooth.hasDot (hf : P.Smooth f) (hq : q ∈ P.R) :
    HasDerivAt (fun r : ℝ => f (q.1,q.2+r•ϑ)) (dot ϑ f q) 0 := by
  have h := hf.angle hq
  have hl : HasDerivAt (fun r : ℝ => q.2+r•ϑ) ϑ 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const ϑ).const_add q.2)
  rw [hf.dot_eq ϑ hq]
  exact h.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)

theorem Smooth.D (hf : P.Smooth f) : P.Smooth (P.D f) := by
  have h : ContDiffOn ℝ ∞ (fderivWithin ℝ f P.R) P.R :=
    hf.fderivWithin P.uniqueR (by simp)
  exact (h.clm_comp contDiffOn_const).congr fun q hq => hf.D_eq hq

theorem Smooth.dot (hf : P.Smooth f) : P.Smooth (dot ϑ f) := by
  have h : ContDiffOn ℝ ∞ (fderivWithin ℝ f P.R) P.R :=
    hf.fderivWithin P.uniqueR (by simp)
  exact (h.clm_apply contDiffOn_const).congr fun q hq => hf.dot_eq ϑ hq

theorem Smooth.lift {a : V → F} (ha : ContDiffOn ℝ ∞ a P.K) : P.Smooth (fun q => a q.1) :=
  ha.comp contDiffOn_fst fun _ hq => hq.1

theorem Smooth.const (a : F) : P.Smooth (fun _ => a) := contDiffOn_const

theorem Smooth.congr (hf : P.Smooth f) (he : EqOn f' f P.R) : P.Smooth f' :=
  ContDiffOn.congr hf he

theorem D_congr (he : EqOn f f' P.R) (hq : q ∈ P.R) : P.D f q = P.D f' q := by
  have h : (fun z => f (z,q.2)) =ᶠ[𝓝[P.S] q.1] fun z => f' (z,q.2) := by
    filter_upwards [nhdsK hq] with z hz using he ⟨hz,hq.2⟩
  exact h.fderivWithin_eq (he hq)

theorem dot_congr (he : EqOn f f' P.R) (hq : q ∈ P.R) :
    AngularGeometry.dot ϑ f q = AngularGeometry.dot ϑ f' q := by
  have h : (fun ξ => f (q.1,ξ)) =ᶠ[𝓝 q.2] fun ξ => f' (q.1,ξ) := by
    filter_upwards [P.openΞ.mem_nhds hq.2] with ξ hξ using he ⟨hq.1,hξ⟩
  exact congrArg (fun A : Θ →L[ℝ] F => A ϑ) h.fderiv_eq

/-- The angular and the spacetime derivative commute, also on a time cap. -/
theorem Smooth.dot_D (hf : P.Smooth f) (hq : q ∈ P.R) :
    AngularGeometry.dot ϑ (P.D f) q = P.D (AngularGeometry.dot ϑ f) q := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f P.R) P.R :=
    hf.fderivWithin P.uniqueR (by simp)
  have ht := (hd.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hs := (hf q hq).isSymmSndFDerivWithinAt
    (by simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ∞):ℕ∞ω) ≤ ∞)) P.uniqueR (closureR hq) hq
  have h₁ := (ht.clm_comp (hasFDerivWithinAt_const (ContinuousLinearMap.inl ℝ V Θ) q P.R)).congr
    (fun w hw => hf.D_eq hw) (hf.D_eq hq)
  have h₂ := (ht.clm_apply (hasFDerivWithinAt_const ((0:V),ϑ) q P.R)).congr
    (fun w hw => hf.dot_eq ϑ hw) (hf.dot_eq ϑ hq)
  rw [hf.D.dot_eq ϑ hq,(hf.dot ϑ).D_eq hq,h₁.fderivWithin (P.uniqueR q hq),
    h₂.fderivWithin (P.uniqueR q hq)]
  ext X
  simpa using hs (0,ϑ) (X,0)

/-- Symmetry of the second spacetime differential, also on a time cap. -/
theorem Smooth.second_symm (hf : P.Smooth f) (hq : q ∈ P.R) (X Y : V) :
    P.D (P.D f) q X Y = P.D (P.D f) q Y X := by
  have hs := (hf q hq).isSymmSndFDerivWithinAt
    (by simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ∞):ℕ∞ω) ≤ ∞)) P.uniqueR (closureR hq) hq
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f P.R) P.R :=
    hf.fderivWithin P.uniqueR (by simp)
  have ht := (hd.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have h₁ := (ht.clm_comp (hasFDerivWithinAt_const (ContinuousLinearMap.inl ℝ V Θ) q P.R)).congr
    (fun w hw => hf.D_eq hw) (hf.D_eq hq)
  rw [hf.D.D_eq hq,h₁.fderivWithin (P.uniqueR q hq)]
  simpa using hs (X,0) (Y,0)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem dot_lift (a : V → F) (q : V × Θ) : AngularGeometry.dot ϑ (fun q => a q.1) q = 0 := by
  simp [AngularGeometry.dot]

end Patch
end Curvature.Optical.AngularGeometry
