import Curvature.Einstein.GraphFlux.Leibniz

/-!
# Scalar divergence and flux on a compactly supported time graph

All integrals below are with respect to Lebesgue measure. Compact
support is required only on the closed slab. Derivatives outside the
spatial support vanish even at the time faces, by uniqueness of the
within derivative on a nontrivial interval.

See `st:fm029-4:graph-flux`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.GraphFlux
open Sobolev (axis)

variable {ℓ b : ℝ} {f : Space → ℝ} {O : Set Domain} {e : Domain → ℝ} {p : Domain → Space}

def time (e : Domain → ℝ) (z : Domain) := fderiv ℝ e z (1,0)

def space (p : Domain → Space) (i : Fin 3) (z : Domain) := fderiv ℝ p z (0,axis i) i

def divergence (e : Domain → ℝ) (p : Domain → Space) (z : Domain) :=
  time e z + ∑ i, space p i z

def flux (f : Space → ℝ) (e : Domain → ℝ) (p : Domain → Space) (x : Space) :=
  e (f x,x) - fderiv ℝ f x (p (f x,x))

structure Current (ℓ b : ℝ) (O : Set Domain) (e : Domain → ℝ) (p : Domain → Space) : Prop where
  lt : ℓ < b
  openSet : IsOpen O
  contains : Icc ℓ b ×ˢ univ ⊆ O
  scalar : ContDiffOn ℝ 1 e O
  vector : ContDiffOn ℝ 1 p O

namespace Current

variable (h : Current ℓ b O e p)
include h

theorem mem {t : ℝ} (ht : t ∈ Icc ℓ b) (x : Space) : (t,x) ∈ O :=
  h.contains ⟨ht,trivial⟩

theorem time_continuous : ContinuousOn (time e) O :=
  (h.scalar.continuousOn_fderiv_of_isOpen h.openSet le_rfl).clm_apply continuousOn_const

theorem space_continuous (i : Fin 3) : ContinuousOn (space p i) O :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn
    ((h.vector.continuousOn_fderiv_of_isOpen h.openSet le_rfl).clm_apply continuousOn_const)

theorem divergence_continuous : ContinuousOn (divergence e p) O :=
  h.time_continuous.add (continuousOn_finsetSum _ fun i _ => h.space_continuous i)

theorem time_derivative {s : ℝ} (hs : s ∈ Icc ℓ b) (x : Space) :
    HasDerivAt (fun t => e (t,x)) (time e (s,x)) s :=
  ((h.scalar.contDiffAt (h.openSet.mem_nhds (h.mem hs x))).differentiableAt one_ne_zero)
    |>.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

theorem flux_continuous (hf : ContDiff ℝ 1 f) (ht : ∀ x, f x ∈ Ioo ℓ b) :
    Continuous (flux f e p) := by
  have hm := fun x => h.mem (Ioo_subset_Icc_self (ht x)) x
  have hc : Continuous (fun x => (f x,x)) := hf.continuous.prodMk continuous_id
  exact (h.scalar.continuousOn.comp_continuous hc hm).sub
    ((hf.continuous_fderiv one_ne_zero).clm_apply (h.vector.continuousOn.comp_continuous hc hm))

theorem component_deriv (i : Fin 3) {z : Domain} (hz : z ∈ O) :
    fderiv ℝ (fun y => p y i) z (0,axis i) = space p i z := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := (h.vector.contDiffAt (h.openSet.mem_nhds hz)).differentiableAt one_ne_zero
  exact DFunLike.congr_fun (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv _

variable {K : Set Space} (hk : IsCompact K)
    (hs : ∀ t ∈ Icc ℓ b, ∀ x ∉ K, e (t,x) = 0 ∧ p (t,x) = 0)
include hk hs

theorem divergence_zero {t : ℝ} (ht : t ∈ Icc ℓ b) {x : Space} (hx : x ∉ K) :
    divergence e p (t,x) = 0 := by
  have hd : HasDerivWithinAt (fun r => e (r,x)) 0 (Icc ℓ b) t :=
    (hasDerivWithinAt_const _ _ (0:ℝ)).congr_of_mem (fun r hr => (hs r hr _ hx).1) ht
  have he := ((h.time_derivative ht x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h.lt _ ht)).symm.trans
    (hd.derivWithin (uniqueDiffOn_Icc h.lt _ ht))
  rw [divergence,he,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hm : (fun y => p (t,y)) =ᶠ[𝓝 x] fun _ => 0 :=
    (hk.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => (hs t ht y hy).2
  have hi := (h.vector.contDiffAt (h.openSet.mem_nhds (h.mem ht x))).differentiableAt one_ne_zero
  have hy : HasFDerivAt (fun y => p (t,y))
      ((fderiv ℝ p (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    hi.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id _))
  have hz := DFunLike.congr_fun (hy.fderiv.symm.trans hm.fderiv_eq) (axis i)
  rw [fderiv_fun_const] at hz
  exact congrArg (fun v : Space => v i) hz

theorem compact_divergence : IntegrableOn (divergence e p) (Icc ℓ b ×ˢ univ) := by
  have hK : IsCompact (Icc ℓ b ×ˢ K) := isCompact_Icc.prod hk
  have hi : IntegrableOn (divergence e p) (Icc ℓ b ×ˢ K) := (h.divergence_continuous.mono ((prod_mono Subset.rfl (subset_univ K)).trans
    h.contains)).integrableOn_compact hK
  rw [← integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)]
  apply (integrable_indicator_iff hK.measurableSet).mpr hi |>.congr
  apply Eventually.of_forall
  rintro ⟨t,x⟩
  by_cases ht : t ∈ Icc ℓ b
  · by_cases hx : x ∈ K
    · simp [ht,hx]
    · simp [ht,hx,h.divergence_zero hk hs ht hx]
  · simp [ht]

end Current
end Curvature.Einstein.GraphFlux
