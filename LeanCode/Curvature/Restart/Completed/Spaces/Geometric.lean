import Curvature.Restart.Completed.Spaces.Equivalence

/-!
# The geometric description of `E_*`

The first claim of `st:restart:completed-wave:spaces`. A pair of scalar functions belongs to `E_*`
exactly when both are in `L⁶(dμ)` and the differentials and the distributional Hessian on the
leaf are in `L²(dμ)` with geometric lengths. For geometric data `D_xp = ∇p + Γp` is locally
square integrable, so the converse bound of `Slice` applies.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Distributions
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form christoffel)
open Sobolev Sobolev.Homogeneous
open Background (weakHessian weakHessian_eq weakHessian_integrable)

variable {G : Domain 3 → Form (Domain 3)} {Λ L : ℝ} {η : Ioc (0:ℝ) 1} {v w : Domain 3 → ℂ}

/-- `p` is the weak differential of `v` and its geometric length is in `L²(dμ)`. -/
structure SquareDifferential (G : Domain 3 → Form (Domain 3)) (v : Domain 3 → ℂ)
    (p : Domain 3 → Domain 3 →L[ℝ] ℂ) : Prop where
  weak : ∀ i, HasWeakDeriv volume ⊤ [axis i] v fun x => p x (axis i)
  finite : eLpNorm (fun x => length (G x) (p x)) 2 (leafVolume G) < ⊤

/-- `A` represents the distribution `∇p = D_xp - Γp` and its geometric length is in `L²(dμ)`. -/
structure SquareHessian (G : Domain 3 → Form (Domain 3)) (p : Domain 3 → Domain 3 →L[ℝ] ℂ)
    (A : Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℂ) : Prop where
  measurable : AEStronglyMeasurable A volume
  represents : ∀ i j (φ : 𝓓((⊤ : Opens (Domain 3)),ℝ)),
    weakHessian G p i j φ = ∫ x, φ x • A x (axis i) (axis j)
  finite : eLpNorm (fun x => length₂ (G x) (A x)) 2 (leafVolume G) < ⊤

/-- The pairs with `v,w ∈ L⁶(dμ)` and `dv,dw,∇²v ∈ L²(dμ)`. -/
def GeometricPair (G : Domain 3 → Form (Domain 3)) (v w : Domain 3 → ℂ) : Prop :=
  MemLp v 6 (leafVolume G) ∧ MemLp w 6 (leafVolume G) ∧
    (∃ p, SquareDifferential G v p ∧ ∃ A, SquareHessian G p A) ∧ ∃ q, SquareDifferential G w q

section Measurable

/-- A covector field is measurable when its entries are. -/
theorem measurable_of_entries {p : Domain 3 → Domain 3 →L[ℝ] ℂ}
    (h : ∀ i, AEStronglyMeasurable (fun x => p x (axis i)) volume) :
    AEStronglyMeasurable p volume := by
  obtain ⟨R,hR⟩ := exists_reconstruct 3 ℂ
  have hs : AEStronglyMeasurable (fun x => ∑ i, R i (p x (axis i))) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (R i).continuous.comp_aestronglyMeasurable (h i)
  exact hs.congr (.of_forall fun x => hR (p x))

theorem weak_measurable {vs : List (Domain 3)} {f g : Domain 3 → ℂ}
    (h : HasWeakDeriv volume ⊤ vs f g) : AEStronglyMeasurable g volume := by
  have ht := h.target
  rw [Opens.coe_top,locallyIntegrableOn_univ] at ht
  exact ht.aestronglyMeasurable

end Measurable

variable (hG : SliceMetric G Λ L)
include hG

/-- A class with geometric regularity of first order belongs to `Ḣ¹`. -/
theorem SquareDifferential.exists_class {p : Domain 3 → Domain 3 →L[ℝ] ℂ}
    (h : SquareDifferential G v p) (hv : MemLp v 6 (leafVolume G)) :
    MemLp (fun x => arr (p x)) 2 volume ∧ ∃ V : HomOne, (V.value : Domain 3 → ℂ) =ᵐ[volume] v ∧
      (V.gradient : Domain 3 → Gradient 3 ℂ) =ᵐ[volume] fun x => arr (p x) := by
  have hm := measurable_of_entries fun i => weak_measurable (h.weak i)
  have hp : MemLp (fun x => arr (p x)) 2 volume :=
    ⟨(arrE 3 ℂ).continuous.comp_aestronglyMeasurable hm,
      (eLpNorm_length hG.elliptic (by norm_num) p).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.finite)⟩
  have hv' := (memLp_leaf hG.elliptic (by norm_num)).mp hv
  exact ⟨hp,exists_representative ℂ
    ⟨(hv'.locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun j => h.weak j⟩ hv' hp⟩

/-- The geometric Hessian determines a covector field with square integrable derivatives. -/
theorem SquareHessian.localH1 {p : Domain 3 → Domain 3 →L[ℝ] ℂ}
    {A : Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℂ} (h : SquareHessian G p A)
    (hp : MemLp (fun x => arr (p x)) 2 volume) : LocalH1 ⊤ p fun x => A x + conn G p x := by
  have hg := hG.positive
  have hs := localSquare_of_memLp (memLp_of_arr hp)
  have ha : MemLp (fun x => arr₂ (A x)) 2 volume :=
    ⟨(arrE₂ 3 ℂ).continuous.comp_aestronglyMeasurable h.measurable,
      (eLpNorm_length₂ hG.elliptic (by norm_num) A).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.finite)⟩
  have hA : LocalSquare ⊤ A := localSquare_of_memLp (memLp_of_arr₂ ha)
  have hz : LocalSquare ⊤ (fun _ : Domain 3 => (0 : Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℂ)) :=
    fun _ _ _ => MemLp.zero
  have hc := covariant_local hg hs hz
  have hP : LocalSquare ⊤ fun x => A x + conn G p x := by
    intro K hK hk
    refine ((hA K hK hk).sub (hc K hK hk)).ae_eq (.of_forall fun x => ?_)
    ext a b
    change A x a b - (0 - conn G p x a b) = A x a b + conn G p x a b
    ring
  refine localH1_of_entries hs hP fun i j => ?_
  have hi := localSquare_locallyIntegrable hs
  refine ⟨localSquare_locallyIntegrable (localSquare_apply hs (axis j)),
    localSquare_locallyIntegrable (localSquare_apply (localSquare_apply hP (axis i)) (axis j)),
    fun φ => ?_⟩
  have hφ := (weakHessian_integrable hg.toIsMetricOn hi i j φ).2
  have ht := integrable_test_smul
    (localSquare_locallyIntegrable (localSquare_apply (localSquare_apply hA (axis i)) (axis j))) φ
  have he := h.represents i j φ
  have hs' : (fun x => φ x • (A x + conn G p x) (axis i) (axis j)) = fun x =>
      φ x • A x (axis i) (axis j) + φ x • p x (christoffel G x (axis i) (axis j)) := by
    funext x
    rw [add_apply,add_apply,smul_add]
    rfl
  rw [hs',integral_add ht hφ,← he,weakHessian,sub_add_cancel]
  simp only [List.length_singleton,pow_one,neg_smul,one_smul,testD_cons,testD_nil]

/-- The array on the leaf is the distributional Hessian of the position. -/
theorem leafHessian_square (u : Graph η) :
    SquareHessian G (differential (Graph.position u)) (leafHessian G u) := by
  have hu := graph_localH1 u
  obtain ⟨m₁,m₂⟩ := localH1_measurable hu
  refine ⟨hG.covariant_measurable m₁ m₂,fun i j φ => ?_,(size_hessian hG u).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
  refine weakHessian_eq hG.positive.toIsMetricOn (localSquare_locallyIntegrable hu.value) ?_ φ
  exact (localH1_entries.mp hu j).weak i

/-- `E_*` is the set of pairs with `v,w ∈ L⁶(dμ)` and `dv,dw,∇²v ∈ L²(dμ)`. -/
theorem graph_iff_geometric (η : Ioc (0:ℝ) 1) (v w : Domain 3 → ℂ) :
    (∃ u : Graph η, ((Graph.position u).value : Domain 3 → ℂ) =ᵐ[volume] v ∧
      ((Graph.velocity u).value : Domain 3 → ℂ) =ᵐ[volume] w) ↔ GeometricPair G v w := by
  have hr {s t : Domain 3 → ℂ} (h : s =ᵐ[volume] t) :
      s =ᵐ[volume.restrict ((⊤ : Opens (Domain 3)) : Set (Domain 3))] t := ae_restrict_of_ae h
  constructor
  · rintro ⟨u,hv,hw⟩
    have hd {V : HomOne} {s : Domain 3 → ℂ} (h : (V.value : Domain 3 → ℂ) =ᵐ[volume] s) :
        SquareDifferential G s (differential V) := by
      refine ⟨fun i => ?_,(size_differential hG V).1.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
      simp only [differential,cov_axis]
      exact (V.weak.2 i).congr (hr h) .rfl
    have h6 {V : HomOne} {s : Domain 3 → ℂ} (h : (V.value : Domain 3 → ℂ) =ᵐ[volume] s) :
        MemLp s 6 (leafVolume G) :=
      (memLp_leaf hG.elliptic (by norm_num)).mpr ((Lp.memLp _).ae_eq h)
    exact ⟨h6 hv,h6 hw,⟨_,hd hv,_,leafHessian_square hG u⟩,_,hd hw⟩
  · rintro ⟨hv,hw,⟨p,hp,A,hA⟩,q,hq⟩
    obtain ⟨mp,V,hV,hV'⟩ := hp.exists_class hG hv
    obtain ⟨-,W,hW,-⟩ := hq.exists_class hG hw
    have h1 := hA.localH1 hG mp
    have hc : covariant G p (fun x => A x + conn G p x) = A := by
      funext x
      rw [covariant_conn,add_sub_cancel_right]
    have hf : eLpNorm (fun x => length₂ (G x)
        (covariant G p (fun x => A x + conn G p x) x)) 2 (leafVolume G) < ⊤ := by
      rw [hc]
      exact hA.finite
    have hP : MemLp (fun x => arr₂ (A x + conn G p x)) 2 volume :=
      ⟨(arrE₂ 3 ℂ).continuous.comp_aestronglyMeasurable (localH1_measurable h1).2,
        (hG.hessian_backward h1 mp hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩
    refine ⟨Graph.mk V W (hP.toLp _) fun i j => ?_,?_,hW⟩
    · refine ((localH1_entries.mp h1 j).weak i).congr (ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
      · filter_upwards [hV'] with x hx
        rw [hx]
        rfl
      · filter_upwards [hP.coeFn_toLp] with x hx
        rw [hx]
        rfl
    · rw [Graph.position_mk]
      exact hV

end Curvature.Restart.Completed
