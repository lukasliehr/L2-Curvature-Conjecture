import Curvature.Extension.Classical.Derivative

/-!
# Bounded maps on the Hilbert spaces of the coupled system

Definition 42.2, `st:classical-extension:coupled`. A bounded linear
map of fibres acts by the same map on each weak derivative. The norm
bound is unchanged, with either the ordered or multi-index convention.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted Mixed

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι} {U : Region}
    {f : X → E}

omit [CompleteSpace E] [CompleteSpace F] in
theorem map_local (φ : E →L[ℝ] F) (hf : LocalL2 U f) :
    LocalL2 U (fun x => φ (f x)) :=
  fun C hc hC => (hf C hc hC).continuousLinearMap_comp φ

theorem map_weak (φ : E →L[ℝ] F) (hf : LocalSobolev U s f) (α : JetIndex s) :
    Sobolev.HasWeakPartial U α.val (fun x => φ (f x))
      (fun x => φ (derivative U α.val f x)) := by
  have hd := hf.derivative_local α
  refine ⟨(map_local φ hf.localL2).locallyIntegrable, (map_local φ hd).locallyIntegrable, ?_⟩
  intro ψ
  have he := congrArg φ (Sobolev.HasWeakDeriv.equation (hf.weak α) ψ)
  rw [map_smul, ← φ.integral_comp_comm (Sobolev.integrable_test_smul hd.locallyIntegrable ψ),
    ← φ.integral_comp_comm (Sobolev.integrable_test_smul hf.localL2.locallyIntegrable _)] at he
  simpa only [map_smul] using he

theorem map_term (φ : E →L[ℝ] F) (hf : LocalSobolev U s f) (ν : ℝ) (α : JetIndex s) :
    term U ν α.val (fun x => φ (f x)) =ᵐ[vol U] fun x => φ (term U ν α.val f x) := by
  filter_upwards [derivative_unique (map_weak φ hf α)] with x hx
  rw [term, term, hx, map_smul]

theorem Mem.map (φ : E →L[ℝ] F) (hf : Mem U s ν f) : Mem U s ν (fun x => φ (f x)) := by
  refine ⟨⟨map_local φ hf.1.localL2, ?_⟩, multiNorm_finite_iff.mpr ?_⟩
  · intro α
    exact ⟨_, map_local φ (hf.1.derivative_local α), map_weak φ hf.1 α⟩
  · intro α
    rw [termNorm, eLpNorm_congr_ae (map_term φ hf.1 ν α)]
    exact ((hf.term_mem α).continuousLinearMap_comp φ).2

def mapValue (φ : E →L[ℝ] F) (u : Space L E ν) : Space L F ν :=
  (u.mem.map φ).toSpace L

theorem mapValue_repr (φ : E →L[ℝ] F) (u : Space L E ν) :
    (mapValue φ u).repr =ᵐ[vol ⊤] fun x => φ (u.repr x) :=
  (u.mem.map φ).repr_toSpace L

theorem mapValue_entry (φ : E →L[ℝ] F) (u : Space L E ν) (i : ι) :
    ⇑((mapValue φ u).val i) =ᵐ[vol ⊤] fun x => φ (u.val i x) := by
  refine ((mapValue φ u).entry_ae i).trans
    ((term_congr (mapValue φ u).mem.1 (mapValue_repr φ u) ν (L.idx i)).trans ?_)
  exact (map_term φ u.mem.1 ν (L.idx i)).trans ((u.entry_ae i).symm.fun_comp φ)

theorem norm_mapValue_le (φ : E →L[ℝ] F) (u : Space L E ν) :
    ‖mapValue φ u‖ ≤ ‖φ‖ * ‖u‖ := by
  change ‖(mapValue φ u).val‖ ≤ ‖φ‖ * ‖u.val‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mapValue_entry φ u i] with x hx
  rw [hx]
  exact φ.le_opNorm _

def mapField (L : Layout s ι) (ν : ℝ) (φ : E →L[ℝ] F) : Space L E ν →L[ℝ] Space L F ν := by
  let A : Space L E ν →ₗ[ℝ] Space L F ν :=
    { toFun := mapValue φ
      map_add' := by
        intro u v
        apply Space.ext
        filter_upwards [mapValue_repr φ (u + v), mapValue_repr φ u, mapValue_repr φ v,
          Space.repr_add u v, Space.repr_add (mapValue φ u) (mapValue φ v)] with x ha hu hv he hf
        rw [ha, hf, he, Pi.add_apply, Pi.add_apply, hu, hv, map_add]
      map_smul' := by
        intro c u
        apply Space.ext
        rw [RingHom.id_apply]
        filter_upwards [mapValue_repr φ (c • u), mapValue_repr φ u,
          Space.repr_smul c u, Space.repr_smul c (mapValue φ u)] with x hs hu he hf
        rw [hs, hf, he, Pi.smul_apply, Pi.smul_apply, hu, map_smul] }
  exact A.mkContinuous ‖φ‖ (norm_mapValue_le φ)

theorem mapField_repr (φ : E →L[ℝ] F) (u : Space L E ν) :
    (mapField L ν φ u).repr =ᵐ[vol ⊤] fun x => φ (u.repr x) :=
  mapValue_repr φ u

theorem norm_mapField (L : Layout s ι) (ν : ℝ) (φ : E →L[ℝ] F) :
    ‖mapField L ν φ‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) (norm_mapValue_le φ)

def shiftDerivative (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : ℕ) {ν μ : ℝ} (he : ν - 1 = μ) (i : Spatial) :
    Ordered E (s + 1) ν →L[ℝ] Ordered E s μ :=
  he ▸ orderedDerivative E s ν i

theorem shiftDerivative_repr {μ : ℝ} (he : ν - 1 = μ) (i : Spatial) (u : Ordered E (s + 1) ν) :
    (shiftDerivative E s he i u).repr =ᵐ[vol ⊤] derivative ⊤ (unitIndex i) u.repr := by
  subst μ
  exact first_repr (orderedLayout s) i u

theorem norm_shiftDerivative {μ : ℝ} (he : ν - 1 = μ) (i : Spatial) :
    ‖shiftDerivative E s he i‖ ≤ 1 := by
  subst μ
  exact norm_orderedDerivative _ _ _ _

def dA (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (i : Spatial) :
    A E →L[ℝ] T E := shiftDerivative E 1 (by norm_num) i

def dT (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (i : Spatial) :
    T E →L[ℝ] Z E := shiftDerivative E 0 (by norm_num) i

theorem dA_repr (i : Spatial) (u : A E) :
    (dA E i u).repr =ᵐ[vol ⊤] derivative ⊤ (unitIndex i) u.repr :=
  shiftDerivative_repr _ i u

theorem dT_repr (i : Spatial) (u : T E) :
    (dT E i u).repr =ᵐ[vol ⊤] derivative ⊤ (unitIndex i) u.repr :=
  shiftDerivative_repr _ i u

theorem norm_dA (i : Spatial) : ‖dA E i‖ ≤ 1 := norm_shiftDerivative _ _
theorem norm_dT (i : Spatial) : ‖dT E i‖ ≤ 1 := norm_shiftDerivative _ _

end Curvature.Extension.Classical
