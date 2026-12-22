import Curvature.Optical.NormalizedPhase.RayBounds

/-!
# Fields of a phase on two products

For Theorem `st:active-optical:ray-chart:quantitative`. The fields of a phase at a point and an
angle only depend on the phase at this angle near the point. This compares a product over
`[0,τ)` with its closure, and the two signed phases at opposite angles.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family)
open Chart (Form Lin)

variable {τ τ' m m' : ℝ} {I I' : Set ℝ}

/-- The second product has the same coefficients and contains the first one as a relatively
open part. -/
structure Product.Extends (P : Product τ m I) (P' : Product τ' m' I') : Prop where
  subset : I ⊆ I'
  germ : ∀ t ∈ I, 𝓝[I] t = 𝓝[I'] t
  n : P.n = P'.n
  g : P.g = P'.g

namespace Product.Extends

theorem refl (P : Product τ m I) : P.Extends P := ⟨Subset.rfl,fun _ _ => rfl,rfl,rfl⟩

variable {P : Product τ m I} {P' : Product τ' m' I'} (A : P.Extends P')
include A

theorem mem {p : Event} (hp : p ∈ P.slab) : p ∈ P'.slab := ⟨A.subset hp.1,mem_univ _⟩

theorem h : P.h = P'.h := funext fun p => by rw [Product.h,Product.h,A.g]

theorem metric : P.metric = P'.metric := funext fun p => by
  rw [Product.metric,Product.metric,A.h,A.n]

theorem T : P.T = P'.T := funext fun p => by rw [Product.T,Product.T,A.n]

theorem length : P.length = P'.length := funext fun p => funext fun v => by
  rw [Product.length,Product.length,A.h]

variable {p : Event} (hp : p ∈ P.slab)
include hp

theorem nhds : 𝓝[P.slab] p = 𝓝[P'.slab] p := by
  obtain ⟨t,x⟩ := p
  rw [Product.slab,Product.slab,Slab.side,Slab.side,nhdsWithin_prod_eq,nhdsWithin_prod_eq,
    A.germ t hp.1]

theorem fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : Event → F}
    (hf : EqOn f f' P.slab) : fderivWithin ℝ f P.slab p = fderivWithin ℝ f' P'.slab p :=
  (fderivWithin_congr hf (hf hp)).trans
    (fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEq.mp (A.nhds hp)))

theorem Γ : P.Γ p = P'.Γ p := by
  rw [Product.Γ,Product.Γ,A.fderiv hp (f' := P'.metric) (fun q _ => by rw [A.metric]),A.metric]

theorem cov {Y Y' : Event → Event} (hY : EqOn Y Y' P.slab) : P.cov Y p = P'.cov Y' p := by
  rw [Product.cov,Product.cov,A.fderiv hp hY,A.Γ hp,hY hp]

theorem second {Y Y' : Event → Event} (hY : EqOn Y Y' P.slab) :
    P.second Y p = P'.second Y' p := by
  rw [Product.second,Product.second,A.cov hp hY,A.metric]

theorem k : P.k p = P'.k p := by
  rw [Product.k,Product.k,A.second hp (Y' := P'.T) fun q _ => by rw [A.T]]

theorem slope {f f' : Event → ℝ} (hf : EqOn f f' P.slab) : P.slope f p = P'.slope f' p := by
  have he : (fun x => f (p.1,x)) = fun x => f' (p.1,x) :=
    funext fun x => hf (x := (p.1,x)) ⟨hp.1,mem_univ _⟩
  rw [Product.slope,Product.slope,A.h,he]

theorem a : P.a p = P'.a p := A.slope hp fun q _ => by rw [A.n]

/-! ### Fields of a phase -/

variable {U U' : Family} {θ θ' : Sphere}
    (hU : ∀ q ∈ P.slab, U (q.1,q.2,θ) = U' (q.1,q.2,θ'))
include hU

theorem TU : P.TU U p θ = P'.TU U' p θ' := by
  have he : EqOn (fun s => U (s,p.2,θ)) (fun s => U' (s,p.2,θ')) I :=
    fun s hs => hU (s,p.2) ⟨hs,mem_univ _⟩
  rw [Product.TU,Product.TU,A.n,derivWithin_congr he (he hp.1),
    derivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEq.mp (A.germ p.1 hp.1))]

theorem grad : P.grad U p θ = P'.grad U' p θ' := A.slope hp fun q hq => hU q hq

theorem b : P.b U p θ = P'.b U' p θ' := by
  rw [Product.b,Product.b,A.grad hp hU,A.length]

theorem V : P.V U p θ = P'.V U' p θ' := by
  rw [Product.V,Product.V,A.b hp hU,A.grad hp hU]

theorem velocity : P.velocity U θ p = P'.velocity U' θ' p := by
  rw [Product.velocity,Product.velocity,A.V hp hU,A.n]

theorem L : P.L U p θ = P'.L U' p θ' := by
  rw [Product.L,Product.L,A.V hp hU,A.T]

theorem proj : P.proj U p θ = P'.proj U' p θ' := by
  rw [Product.proj,Product.proj,A.V hp hU,A.h]

theorem d : P.d U p θ = P'.d U' p θ' := by
  rw [Product.d,Product.d,A.V hp hU,A.h,A.k hp,A.a hp]

theorem kappa : P.kappa U p θ = P'.kappa U' p θ' := by
  rw [Product.kappa,Product.kappa,A.V hp hU,A.k hp,A.proj hp hU]

theorem kappaBar : P.kappaBar U p θ = P'.kappaBar U' p θ' := by
  rw [Product.kappaBar,Product.kappaBar,A.kappa hp hU,A.h,A.a hp,A.proj hp hU]

theorem chi : P.chi U p θ = P'.chi U' p θ' := by
  rw [Product.chi,Product.chi,A.second hp (fun q hq => A.L hq hU),A.proj hp hU]

theorem zeta : P.zeta U p θ = P'.zeta U' p θ' := by
  rw [Product.zeta,Product.zeta,A.kappa hp hU,Product.dlogb,Product.dlogb,
    A.fderiv hp (fun q hq => congrArg Real.log (A.b hq hU)),A.proj hp hU]

/-- The four magnitudes in the hypothesis on the rays. -/
theorem norms : P.chiNorm U p θ = P'.chiNorm U' p θ' ∧ |P.d U p θ| = |P'.d U' p θ'| ∧
    P.dualNorm p θ (P.kappaBar U) = P'.dualNorm p θ' (P'.kappaBar U') ∧
    P.dualNorm p θ (P.zeta U) = P'.dualNorm p θ' (P'.zeta U') := by
  refine ⟨?_,by rw [A.d hp hU],?_,?_⟩
  · rw [Product.chiNorm,Product.chiNorm,A.chi hp hU,A.h]
  · rw [Product.dualNorm,Product.dualNorm,A.kappaBar hp hU,A.h]
  · rw [Product.dualNorm,Product.dualNorm,A.zeta hp hU,A.h]

omit hp in
/-- The rays of the two phases through the same point agree on the smaller product. -/
theorem flow {F G F' G' : Event → Space} (hF : PrefixFlow I (P.velocity U θ) F G)
    (hF' : PrefixFlow I' (P'.velocity U' θ') F' G') {t : ℝ} (ht : t ∈ I) (x : Space) :
    F (t,x) = F' (t,x) := by
  refine (hF.unique x (fun s => F' (s,x)) (hF'.initial x) (fun s hs => ?_) ht).symm
  have hd := (hF'.solution x s (A.subset hs)).mono A.subset
  rwa [← A.velocity (p := (s,F' (s,x))) ⟨hs,mem_univ _⟩ hU] at hd

end Product.Extends

end Curvature.Optical.NormalizedPhase
