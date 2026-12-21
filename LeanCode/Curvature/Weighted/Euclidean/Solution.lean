import Curvature.Weighted.Euclidean.Estimate

/-!
# Weighted solutions as actual functions

Every energy solution with weighted source has a full weighted
Hessian. Conversely every element of the proposed domain with the
prescribed Laplacian represents the energy solution. All equalities
between representatives are almost everywhere.

See `sc:weighted-elliptic:euclidean`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Euclidean

open Sobolev Sobolev.Homogeneous Elliptic.QuotientEnergy


variable {u : Energy} {f z z' : X → ℝ} {H : X → Hess}

def laplace (z : X → ℝ) := Elliptic.laplacian (hessian ⊤ z)

private theorem local_of_mem {E : Type*} [NormedAddCommGroup E] {G : X → E}
    (h : MemLp G 2 volume) : LocalL2 ⊤ G := fun _ _ _ => h.restrict _

theorem Regular.identify (h : Regular u f H) :
    LocalSobolev ⊤ 2 (⇑u.value) ∧ gradient ⊤ (⇑u.value) =ᵐ[volume] ⇑u.gradient ∧
      hessian ⊤ (⇑u.value) =ᵐ[volume] H := by
  have hv : LocalL2 ⊤ (⇑u.value) := by
    intro K _ hk
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
    exact ((Lp.memLp u.value).restrict K).mono_exponent (by norm_num)
  have hg := local_of_mem (Lp.memLp u.gradient)
  have hh := local_of_mem h.mem
  have hu := local_of_hessian hv hg hh u.weak h.weak
  have h₁ := (hu.of_le (by decide : 1 ≤ 2)).gradient_unique u.weak
  have h₂ := hu.hessian_unique ((Elliptic.weak_hessian_eq u.weak hg.locallyIntegrable
    hh.locallyIntegrable).mpr h.weak)
  rw [vol_top] at h₁ h₂
  exact ⟨hu,h₁,h₂⟩

theorem Regular.membership (h : Regular u f H) (hw : MemLp (weight • f) 2 volume) :
    MemWeighted ⊤ 2 (-1/2) (⇑u.value) ∧ laplace (⇑u.value) =ᵐ[volume] f := by
  obtain ⟨hv,hg,hh⟩ := h.identify
  refine ⟨mem_central.mpr ⟨hv,(weighted_energy u).1,(Lp.memLp _).ae_eq hg.symm,
    (h.weighted hw).1.ae_eq ?_⟩,?_⟩
  · filter_upwards [hh] with x hx using congrArg (weight x • ·) hx.symm
  · refine EventuallyEq.trans ?_ h.trace
    filter_upwards [hh] with x hx
    rw [laplace,Elliptic.laplacian,Elliptic.laplacian,hx]

theorem Regular.estimate (h : Regular u f H) (hw : MemLp (weight • f) 2 volume)
    (hu : ‖u‖ ≤ 2 * n₂ (weight • f)) :
    ellipticNorm 2 (-1/2) (⇑u.value) ≤ 7 * eLpNorm (weight • f) 2 volume := by
  obtain ⟨_,hg,hh⟩ := h.identify
  obtain ⟨h₁,h₂⟩ := weighted_energy u
  obtain ⟨h₃,h₄⟩ := h.weighted hw
  have he : weight • hessian ⊤ (⇑u.value) =ᵐ[volume] weight • H :=
    hh.mono fun x hx => congrArg (weight x • ·) hx
  apply le_of_sq_eNorm
  rw [central_sq,eLpNorm_congr_ae hg,eLpNorm_congr_ae he]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add
    (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_pow,← Lp.norm_def,
    DotH1.norm_gradient]
  change n₂ (radialQuotient u.value) ^ 2 + ‖u‖ ^ 2 + n₂ (weight • H) ^ 2 ≤
    (7 * n₂ (weight • f)) ^ 2
  have hA := pow_le_pow_left₀ (n₂_nonneg (radialQuotient u.value))
    (h₂.trans (show 2 * ‖u‖ ≤ 4 * n₂ (weight • f) by linarith)) 2
  have hB := pow_le_pow_left₀ (norm_nonneg u) hu 2
  have hC := pow_le_pow_left₀ (n₂_nonneg (weight • H))
    (h₄.trans (show _ ≤ 5 * n₂ (weight • f) by linarith)) 2
  nlinarith only [hA,hB,hC,sq_nonneg (n₂ (weight • f))]

theorem exists_solution (hw : MemLp (weight • f) 2 volume) :
    ∃ z, MemWeighted ⊤ 2 (-1/2) z ∧ laplace z =ᵐ[volume] f ∧
      ellipticNorm 2 (-1/2) z ≤ 7 * eLpNorm (weight • f) 2 volume := by
  obtain ⟨u,he,hb⟩ := energy_solution hw
  obtain ⟨H,h⟩ := he.regular (source_memLp hw)
  exact ⟨u.value,(h.membership hw).1,(h.membership hw).2,h.estimate hw hb⟩

theorem laplace_mem (hz : MemWeighted ⊤ 2 (-1/2) z) :
    MemLp (weight • laplace z) 2 volume := by
  have he : weight • laplace z = Elliptic.laplacian (weight • hessian ⊤ z) := by
    funext x
    change weight x • (∑ i, hessian ⊤ z x i i) = _
    rw [Finset.smul_sum]
    rfl
  rw [he]
  exact trace_mem (mem_central.mp hz).2.2.2

theorem energy_of_solution (hz : MemWeighted ⊤ 2 (-1/2) z) (he : laplace z =ᵐ[volume] f) :
    ∃ u : Energy, ⇑u.value =ᵐ[volume] z ∧ Equation u.gradient f := by
  obtain ⟨hl,hr,hg,hh⟩ := mem_central.mp hz
  have hw := (hl.of_le (by decide : 1 ≤ 2)).weak_gradient
  have hu := (sobolev_three hw hg (Or.inr hr)).1
  obtain ⟨u,hv,hd⟩ := Homogeneous.exists_representative ℝ hw hu hg
  have hH : MemLp (hessian ⊤ z) 2 volume := by
    have hm := hl.hessian_local.aestronglyMeasurable
    rw [vol_top] at hm
    refine hh.of_le hm (.of_forall fun x => ?_)
    change _ ≤ ‖weight x • hessian ⊤ z x‖
    rw [norm_smul,Real.norm_of_nonneg (weight_pos x).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one x)
  have hE := (trace_iff (trace_mem hH) hH hl.weak_derivative_gradient).mpr EventuallyEq.rfl
  exact ⟨u,hv,hE.congr hd.symm he⟩

theorem solution_unique (hz : MemWeighted ⊤ 2 (-1/2) z) (hz' : MemWeighted ⊤ 2 (-1/2) z')
    (he : laplace z =ᵐ[volume] laplace z') : z =ᵐ[volume] z' := by
  obtain ⟨u,hu,h⟩ := energy_of_solution hz he
  obtain ⟨v,hv,h'⟩ := energy_of_solution hz' EventuallyEq.rfl
  rw [h.unique h'] at hu
  exact hu.symm.trans hv

theorem estimate (hz : MemWeighted ⊤ 2 (-1/2) z) :
    ellipticNorm 2 (-1/2) z ≤ 7 * eLpNorm (weight • laplace z) 2 volume := by
  obtain ⟨v,hv,he,hb⟩ := exists_solution (laplace_mem hz)
  rw [hz.1.ellipticNorm_congr (solution_unique hz hv he.symm)]
  exact hb

end Curvature.Weighted.Euclidean
