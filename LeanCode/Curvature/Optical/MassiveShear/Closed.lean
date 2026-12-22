import Curvature.Optical.ClosedData.Vector
import Curvature.Optical.AngularGeometry.PhaseAmbient
import Curvature.Optical.AngularGeometry.SlabOrientation

/-!
# The signed phase of an increasing-time phase

For `st:a19-massive-shear:setting`. At a fixed angle an increasing-time phase `u` on the closed
product `[a,c] × Σ` gives the signed optical function `U = -u` with `TU < 0` and the unit normal
`b∇U = N`. The lapse, the slice metrics, the null lapse and the null vectors are the same.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open ClosedData (cylinder coords includeInterior)
open Slab (Germ side coord)
open NormalFoliation (Data)
open scoped NormalFoliation

/-- The optical function `-u` of an increasing-time phase on a maximal vacuum product. -/
def signed {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {I : Opens ℝ}
    {a : Data (E := E) I M} {O : Set (I × M)} (f : Phase a O) (hd : finrank ℝ E = 3)
    (hv : a.smooth.Vacuum) (hm : ∀ p, a.H p = 0) : Negative a O where
  dimension := hd
  vacuum := hv
  maximal := hm
  isOpen := f.isOpen
  U := -f.u
  smooth := f.smooth.neg
  null p hp := by
    have hg : gradient 𝓘(ℝ,ℝ × E) a.metric (-f.u) p = -gradient 𝓘(ℝ,ℝ × E) a.metric f.u p := by
      rw [gradient,mvfderiv_neg,map_neg]
      rfl
    rw [hg,map_neg,map_neg,neg_apply,neg_neg]
    exact f.null p hp
  negative p hp := by
    rw [act,mvfderiv_neg,neg_apply]
    exact neg_neg_of_pos (f.positive p hp)

namespace NormalSlab

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)
    {a c : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] in
theorem times_eq (hJ : J.carrier = Icc a c) : ClosedData.times a c = times J :=
  Opens.ext (by rw [times,Opens.coe_mk,Opens.coe_mk,hJ,interior_Icc])

/-- A smooth germ within the slab is a smooth extension on the closed cylinder. -/
theorem extends_of_germ {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hJ : J.carrier = Icc a c) {f : ℝ × G → F}
    {z : ℝ × G} (h : Germ J.carrier f z) : Coarea.ExtendsAt ∞ (cylinder a c G) z f := by
  obtain ⟨U,g,ho,hz,hg,he⟩ := h.open_extension
  refine ⟨g,U,ho,hz,hg,?_⟩
  rwa [side,hJ] at he

/-- The normal foliation over an open set of times equal to the time interior. -/
def onTimes {I : Opens ℝ} (hI : I = times J) : Data (E := E) I M where
  interval := by subst hI; exact D.ambient.interval
  dimension := D.ambient.dimension
  n := D.n
  h := D.h
  positive := by subst hI; exact D.ambient.positive
  riemannian := by subst hI; exact D.ambient.riemannian
  lapse := by subst hI; exact D.ambient.lapse
  spatial := by subst hI; exact D.ambient.spatial

theorem onTimes_self : D.onTimes rfl = D.ambient := rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The mean curvature of the slices of the open product. -/
theorem ambient_mean (q : times J × M) : D.ambient.H q = D.mean (slabPoint q) := by
  letI := tangent_finite 𝓘(ℝ,E) q.2
  have hs := (D.riemannian q.1 (interior_subset q.1.2)).invertible q.2
  have h (v : E) : (D.ambient.embedded q.1).shape q.2 v =
      ((D.slice (slabPoint q)).inverse.comp (D.k (slabPoint q))) v := by
    apply hs.injective
    refine ContinuousLinearMap.ext fun w => ?_
    have h₁ := (D.ambient.embedded q.1).shape_lower q.2 v w
    rw [D.ambient.leaf_metric,← D.ambient.second_eq] at h₁
    refine h₁.trans ((D.ambient_second q.1 q.2 v w).trans ?_)
    exact (DFunLike.congr_fun (hs.self_apply_inverse (D.k (slabPoint q) v)) w).symm
  change LinearMap.trace ℝ E _ = LinearMap.trace ℝ E _
  exact congrArg _ (LinearMap.ext h)

end NormalSlab

namespace PositivePhase

open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {p : ℝ × M} {θ : A} {a c : ℝ}

/-- The signed phase `U = -u` on the open time interior. -/
def negative (hθ : θ ∈ O) (hv : D.Vacuum) (hm : D.Maximal) {I : Opens ℝ} (hI : I = times J) :
    Negative (D.onTimes hI) (univ : Set (I × M)) where
  dimension := D.dimension
  vacuum := by subst hI; exact hv
  maximal := by
    subst hI
    exact fun p => (D.ambient_mean p).trans (hm _ (interior_subset (slabPoint_interior p)))
  isOpen := isOpen_univ
  U := fun q => -P.phase θ (q.1,q.2)
  smooth := by
    subst hI
    exact (P.onOpen hθ).smooth.neg
  null := by
    subst hI
    exact (signed (P.onOpen hθ) D.dimension hv fun p =>
      (D.ambient_mean p).trans (hm _ (interior_subset (slabPoint_interior p)))).null
  negative := by
    subst hI
    exact (signed (P.onOpen hθ) D.dimension hv fun p =>
      (D.ambient_mean p).trans (hm _ (interior_subset (slabPoint_interior p)))).negative

/-- The signed optical data on the closed slab at a fixed angle. -/
def closed (hθ : θ ∈ O) (hac : a < c) (hJ : J.carrier = Icc a c) (hv : D.Vacuum)
    (hm : D.Maximal) : ClosedData a c E M where
  lt := hac
  ambient := D.onTimes (times_eq hJ)
  Ω := univ
  isOpen := isOpen_univ
  U := fun p => -P.phase θ p
  interior := P.negative hθ hv hm (times_eq hJ)
  agrees := fun _ => rfl
  positive := fun t ht x => D.positive t (hJ ▸ ht) x
  riemannian := fun t ht => D.riemannian t (hJ ▸ ht)
  lapse_ext := fun χ hχ p hp hx =>
    extends_of_germ hJ (D.smooth_n χ hχ p.1 (hJ ▸ hp.1) p.2 hx)
  spatial_ext := fun χ hχ p hp hx =>
    extends_of_germ hJ (D.smooth_h χ hχ p.1 (hJ ▸ hp.1) p.2 hx)
  phase_ext := fun χ hχ p hp hx => by
    have h := P.smooth χ hχ (chartAt G θ) (chart_mem_maximalAtlas θ) p.1 (hJ ▸ hp.1.1) p.2 hx θ
      ⟨mem_chart_source G θ,hθ⟩
    have hs : ContDiffOn ℝ ∞ (fun z : ℝ × E => ((z.1,z.2,chartAt G θ θ) : ℝ × E × G)) univ :=
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
    have h' := (h.precomp (p := (p.1,χ p.2)) isOpen_univ (mem_univ _) hs
      fun z hz => ⟨hz.1,mem_univ _⟩).postcomp (D := univ) ⟨hJ ▸ hp.1.1,mem_univ _⟩ isOpen_univ
        (mem_univ _) (contDiff_neg (𝕜 := ℝ) (F := ℝ)).contDiffOn
    refine extends_of_germ hJ (h'.congr (Eventually.of_forall fun z => ?_))
    simp only [Function.comp_apply,(chartAt G θ).left_inv (mem_chart_source G θ)]
    rfl
  cap := fun p _ hp => by
    have ht : p.1 ∈ Icc a c := by
      rcases hp with h | h <;> rw [h]
      · exact left_mem_Icc.mpr hac.le
      · exact right_mem_Icc.mpr hac.le
    have h := P.positive p (hJ ▸ ht) θ hθ
    rw [rate,hJ] at h
    have hd : derivWithin (fun t => -P.phase θ (t,p.2)) (Icc a c) p.1 =
        -derivWithin (fun t => P.phase θ (t,p.2)) (Icc a c) p.1 := derivWithin.fun_neg
    change (D.n p)⁻¹ * derivWithin (fun t => -P.phase θ (t,p.2)) (Icc a c) p.1 < 0
    rw [hd,mul_neg]
    exact neg_neg_of_pos h

section Fields

variable (hθ : θ ∈ O) (hac : a < c) (hJ : J.carrier = Icc a c) (hv : D.Vacuum) (hm : D.Maximal)

theorem closed_domain : (P.closed hθ hac hJ hv hm).domain = J.carrier ×ˢ univ := by
  rw [ClosedData.domain,show (P.closed hθ hac hJ hv hm).Ω = univ from rfl,inter_univ,hJ]
  rfl

theorem closed_TU (p : ℝ × M) : (P.closed hθ hac hJ hv hm).TU p = -D.rate p (P.phase θ) := by
  have hd : derivWithin (fun t => -P.phase θ (t,p.2)) (Icc a c) p.1 =
      -derivWithin (fun t => P.phase θ (t,p.2)) (Icc a c) p.1 := derivWithin.fun_neg
  change (D.n p)⁻¹ * derivWithin (fun t => -P.phase θ (t,p.2)) (Icc a c) p.1 = _
  rw [hd,mul_neg,rate,hJ]

theorem closed_b (p : ℝ × M) : (P.closed hθ hac hJ hv hm).b p = P.b p θ := by
  rw [ClosedData.b,closed_TU,inv_neg,neg_neg]
  rfl

theorem closed_T (p : ℝ × M) : (P.closed hθ hac hJ hv hm).T p = D.T p := rfl

theorem closed_V (p : ℝ × M) : (P.closed hθ hac hJ hv hm).V p = P.N p θ := by
  have hg : (P.closed hθ hac hJ hv hm).gradU p = -P.gradU p θ := by
    change (D.h p.1 p.2).inverse (mvfderiv 𝓘(ℝ,E) (-fun x => P.phase θ (p.1,x)) p.2) = _
    rw [mvfderiv_neg,map_neg]
    rfl
  rw [ClosedData.V,closed_b,hg]
  exact congrArg (Prod.mk (0:ℝ)) (smul_neg (A := E) (P.b p θ) (P.gradU p θ))

theorem closed_L (p : ℝ × M) : (P.closed hθ hac hJ hv hm).L p = P.L p θ :=
  congrArg (D.T p + ·) (P.closed_V hθ hac hJ hv hm p)

theorem closed_B (p : ℝ × M) : (P.closed hθ hac hJ hv hm).B p = P.B p θ :=
  congrArg (D.T p - ·) (P.closed_V hθ hac hJ hv hm p)

end Fields

/-- An orientation of the slab orients the signed optical data. -/
def closedOrientation (hθ : θ ∈ O) (hac : a < c) (hJ : J.carrier = Icc a c) (hv : D.Vacuum)
    (hm : D.Maximal) (o : D.Oriented) : (P.closed hθ hac hJ hv hm).Oriented where
  basis := o.basis
  fibre := o.fibre
  local_positive := fun p hp => by
    rw [P.closed_domain hθ hac hJ hv hm] at hp ⊢
    obtain ⟨χ,hχ,-,h⟩ := o.local_positive p hp.1
    exact ⟨χ,hχ,h⟩

end PositivePhase
end Curvature.Optical.AngularGeometry
