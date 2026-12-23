import Curvature.ProductSlab.Atoms.Births
import Curvature.ProductSlab.Atoms.CutAtoms
import Mathlib.Analysis.Convex.Integral

/-!
# Finite approximation of a birth representation

Lemma `st:fd163-1:completed`. The tuple of the budget `b(h_γ)` and of the twelve cut derivatives
of `Ph_γ` is Bochner integrable over the births, and by density of the core its values lie in the
closure of the tuples of the core pairs with births in `[0,S]`. The average over the births is thus
a limit of convex combinations of such tuples, and a convex combination multiplied by the mass
`1 + S` of the births is the tuple of a finite list of cut core atoms.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Impulse (spectralCore mask masked masked_ae)
open Wave (Point)
open Wave.Normal

section Average

variable {Γ E : Type*} [MeasurableSpace Γ] {ν : Measure Γ} [IsFiniteMeasure ν] [NeZero ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral over a finite measure of a function with values in the closure of `s` is a limit
of finite sums `Σ_jw_jz_j` with `z_j ∈ s` and weights `w_j ≥ 0`. -/
theorem integral_finite_sums {Z : Γ → E} (hZ : Integrable Z ν) {s O : Set E}
    (hs : ∀ᵐ γ ∂ν, Z γ ∈ closure s) (hO : IsOpen O) (hm : ∫ γ, Z γ ∂ν ∈ O) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (z : Fin n → E), (∀ j, 0 ≤ w j) ∧ (∀ j, z j ∈ s) ∧
      ∑ j, w j • z j ∈ O := by
  have ha : ⨍ γ, Z γ ∂ν ∈ closure (convexHull ℝ s) :=
    Convex.average_mem (Convex.closure (convex_convexHull ℝ s)) isClosed_closure
      (hs.mono fun γ hγ => closure_mono (subset_convexHull ℝ s) hγ) hZ
  have ho : (fun x : E => ν.real univ • x) ⁻¹' O ∈ 𝓝 (⨍ γ, Z γ ∂ν) := by
    refine (hO.preimage (continuous_const_smul (ν.real univ))).mem_nhds ?_
    change ν.real univ • ⨍ γ, Z γ ∂ν ∈ O
    rwa [measure_smul_average]
  obtain ⟨x,hx,hc⟩ := mem_closure_iff_nhds.mp ha _ ho
  obtain ⟨ι,_,w,z,hw,-,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hc
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,fun j => ν.real univ * w (e j),fun j => z (e j),
    fun j => mul_nonneg measureReal_nonneg (hw _),fun j => hz _,?_⟩
  have h : ∑ j, (ν.real univ * w (e j)) • z (e j) = ν.real univ • ∑ i, w i • z i := by
    rw [Finset.smul_sum,← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
  rw [h]
  exact hx

end Average

variable {S : ℝ} {P : Product S} {B : Set (Point 3)}

/-- The function of a finite sum of cut classes. -/
theorem masked_sum {ι : Type*} [Fintype ι] {w s : ι → ℝ} {F : ι → Lp ℂ 2 (P.volumeOn B)}
    {v : ι → Point 3 → ℂ} (h : ∀ a, F a =ᵐ[P.volumeOn B] v a) :
    ⇑(∑ a, w a • masked ℝ Prod.fst (s a) (F a)) =ᵐ[P.volumeOn B]
      fun p => ∑ a, (if s a ≤ p.1 then w a else 0) • v a p := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun a => w a • masked ℝ Prod.fst (s a) (F a),
    ae_all_iff.mpr fun a => Lp.coeFn_smul (w a) (masked ℝ Prod.fst (s a) (F a)),
    ae_all_iff.mpr fun a => masked_ae (𝕜 := ℝ) measurable_fst (s a) (F a),
    ae_all_iff.mpr h] with p h₁ h₂ h₃ h₄
  rw [h₁,Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h₂ a,Pi.smul_apply,h₃ a,h₄ a,mask]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul,smul_zero]

variable {K : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [SeparableSpace X] {D : AtomData P K X}

/-- The derivatives of a finite list as classes on a compact part of the slab. -/
theorem CutAtoms.deriv_ae {ι : Type*} [Fintype ι] (U : CutAtoms D ι) (hB : IsCompact B)
    (hs : B ⊆ strip 0 S) (i k : Fin 3) :
    ⇑(∑ a, U.weight a • masked ℝ Prod.fst (U.birth a) (D.firstOn hB hs i (U.pair a)))
        =ᵐ[P.volumeOn B] P.d i U.field ∧
      ⇑(∑ a, U.weight a • masked ℝ Prod.fst (U.birth a) (D.secondOn hB hs i k (U.pair a)))
        =ᵐ[P.volumeOn B] P.d i (P.d k U.field) := by
  have hm : ∀ᵐ p ∂P.volumeOn B, p ∈ strip 0 S :=
    (P.volumeOn_ac B).ae_le ((ae_restrict_mem hB.measurableSet).mono fun p hp => hs hp)
  constructor
  · refine (masked_sum fun a => D.firstOn_core hB hs i _ _ (U.rep_smooth a) (U.rep_ae a)).trans ?_
    filter_upwards [hm] with p hp
    exact ((U.deriv_field hp i k).1).symm
  · refine (masked_sum fun a =>
      D.secondOn_core hB hs i k _ _ (U.rep_smooth a) (U.rep_ae a)).trans ?_
    filter_upwards [hm] with p hp
    exact ((U.deriv_field hp i k).2).symm

namespace AtomData

open Product

variable {h : Births S → X}

/-- Finite approximation for integrable coefficients. -/
theorem births_approximation (hh : Integrable h (birthMeasure S)) (hB : IsCompact B)
    (hs : B ⊆ strip 0 S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (U : CutAtoms D (Fin n)),
      ENNReal.ofReal |U.cost - ∫ γ, D.budget (h γ) ∂birthMeasure S| +
        ∑ i, eLpNorm (fun p => P.d i U.field p - D.birthFirst h i p) 2 (P.volumeOn B) +
        ∑ i, ∑ k, eLpNorm (fun p => P.d i (P.d k U.field) p - D.birthSecond h i k p) 2
          (P.volumeOn B) < ENNReal.ofReal δ := by
  haveI : NeZero (birthMeasure S) := ⟨fun h₀ => by
    have h₁ := birthMeasure_univ P.nonneg
    rw [h₀,Measure.coe_zero,Pi.zero_apply,eq_comm,ENNReal.ofReal_eq_zero] at h₁
    linarith [P.nonneg]⟩
  let T : Fin 3 ⊕ Fin 3 × Fin 3 → X →L[ℝ] Lp ℂ 2 (P.volumeOn B) :=
    Sum.elim (D.firstOn hB hs) fun a => D.secondOn hB hs a.1 a.2
  let Z (s : ℝ) (x : X) : ℝ × (Fin 3 ⊕ Fin 3 × Fin 3 → Lp ℂ 2 (P.volumeOn B)) :=
    (D.budget x,fun j => masked ℝ Prod.fst s (T j x))
  let C : Set (ℝ × (Fin 3 ⊕ Fin 3 × Fin 3 → Lp ℂ 2 (P.volumeOn B))) :=
    {z | ∃ x ∈ spectralCore D.spectral, ∃ s ∈ Icc 0 S, Z s x = z}
  have hc (s : ℝ) : Continuous (Z s) := D.budget_continuous.prodMk
    (continuous_pi fun j => (masked ℝ Prod.fst s).continuous.comp (T j).continuous)
  have hb (γ : Births S) : Z (birthTime γ) '' spectralCore D.spectral ⊆ C := by
    rintro - ⟨x,hx,rfl⟩
    exact ⟨x,hx,_,birthTime_mem P.nonneg γ,rfl⟩
  have hC (γ : Births S) : Z (birthTime γ) (h γ) ∈ closure C :=
    closure_mono (hb γ) (mem_closure_image (hc (birthTime γ)).continuousAt (D.core_dense (h γ)))
  have h₁ := (D.birth_budget hh).1
  have h₂ (j) := (births_integrable (T j) hh).1
  have hZ : Integrable (fun γ => Z (birthTime γ) (h γ)) (birthMeasure S) :=
    h₁.prodMk (Integrable.of_eval h₂)
  have he : ∫ γ, Z (birthTime γ) (h γ) ∂birthMeasure S =
      (∫ γ, D.budget (h γ) ∂birthMeasure S,fun j => births (T j) h) := by
    refine (integral_pair h₁ (Integrable.of_eval h₂)).trans (Prod.ext rfl (funext fun j => ?_))
    exact eval_integral h₂ j
  let Φ (z : ℝ × (Fin 3 ⊕ Fin 3 × Fin 3 → Lp ℂ 2 (P.volumeOn B))) : ℝ :=
    |z.1 - ∫ γ, D.budget (h γ) ∂birthMeasure S| + ∑ j, ‖z.2 j - births (T j) h‖
  have hΦ : Continuous Φ := by
    refine (continuous_fst.sub continuous_const).abs.add (continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_apply j).comp continuous_snd).sub continuous_const).norm
  obtain ⟨n,w,z,hw,hz,ho⟩ := integral_finite_sums hZ (.of_forall hC)
    (isOpen_lt hΦ continuous_const) (O := {z | Φ z < δ}) (by
      rw [mem_setOf_eq,he]
      simpa [Φ] using hδ)
  choose x hx s hs' hzj using hz
  let U : CutAtoms D (Fin n) := ⟨x,hx,s,hs',w,hw⟩
  refine ⟨n,U,?_⟩
  have h₀ : (∑ j, w j • z j).1 = U.cost := by
    rw [Prod.fst_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hzj j]; rfl
  have h₃ (j) : (∑ a, w a • z a).2 j = ∑ a, w a • masked ℝ Prod.fst (s a) (T j (x a)) := by
    rw [Prod.snd_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [← hzj a]; rfl
  have hn {F G : Lp ℂ 2 (P.volumeOn B)} {f g : Point 3 → ℂ} (hF : F =ᵐ[P.volumeOn B] f)
      (hG : g =ᵐ[P.volumeOn B] G) :
      eLpNorm (fun p => f p - g p) 2 (P.volumeOn B) = ENNReal.ofReal ‖F - G‖ := by
    rw [ofReal_norm,Lp.enorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hF,hG,Lp.coeFn_sub F G] with p a b c
    rw [c,Pi.sub_apply,a,b]
  have h₄ (i k : Fin 3) := U.deriv_ae hB hs i k
  have h₅ (i k : Fin 3) := D.birth_ae hh hB hs i k
  have hΦU : Φ (∑ j, w j • z j) < δ := ho
  simp only [Φ,h₀,h₃,Fintype.sum_sum_type,Fintype.sum_prod_type] at hΦU
  rw [Finset.sum_congr rfl fun i _ => hn (h₄ i i).1 (h₅ i i).1,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hn (h₄ i k).2 (h₅ i k).2,
    add_assoc]
  refine lt_of_eq_of_lt ?_ (ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr hΦU)
  rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),ENNReal.ofReal_add (by positivity)
    (by positivity),ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_))
  exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _).symm

/-- **Lemma** `st:fd163-1:completed`. For a birth representation of a distribution, a compact part
B of the slab and `δ > 0` there is a finite list of cut core atoms with
`|p_U - P| + Σ‖D'U - D'B‖_{L²(B,dℳ)} < δ`, where `D'` runs over all `e_i` and `e_ie_k`. -/
theorem BirthRepresentation.approximation {T : 𝓓'(openStrip 0 S, ℂ)}
    (H : D.BirthRepresentation T h) (hB : IsCompact B) (hs : B ⊆ strip 0 S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (U : CutAtoms D (Fin n)),
      ENNReal.ofReal |U.cost - ∫ γ, D.budget (h γ) ∂birthMeasure S| +
        ∑ i, eLpNorm (fun p => P.d i U.field p - D.birthFirst h i p) 2 (P.volumeOn B) +
        ∑ i, ∑ k, eLpNorm (fun p => P.d i (P.d k U.field) p - D.birthSecond h i k p) 2
          (P.volumeOn B) < ENNReal.ofReal δ :=
  births_approximation H.integrable hB hs hδ

end AtomData

end Curvature.ProductSlab.FixedPhase
