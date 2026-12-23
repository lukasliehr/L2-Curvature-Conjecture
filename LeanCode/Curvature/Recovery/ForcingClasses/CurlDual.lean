import Curvature.ProductSlab.Potential.Data
import Curvature.Recovery.Entry.Basic
import Curvature.Recovery.Entry.DualBound
import Curvature.Recovery.ForcingClasses.CurlSource

/-!
# Gradient dual of the signed curl source

Lemma `st:fd171-2:curl`. The signed expansion writes `□(curl A)_l` as a sum of a fixed number of
products with bounded real coefficients. Each product is the restriction of a function on the closed
slab with a bound in `L²_t Ḣ⁻¹`. The derivatives of the divergence table and the other table cost
`m² ≤ b`. A mixed connection entry is a multiple of modulus at most one of an independent lowered
entry, so a principal product is an outer derivative of an entry of (B5), an entry of (B10) or an
entry of (B9). The free indices of these three arrays are labels.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.ForcingClasses

open Bel (ChartPoint)
open Connection (Mat Setting ev matrix sign sign_mul)
open GlobalChart (sobolevFactor)
open Optical.Lapse
open Optical.NormalizedPhase.Interval
open Optical.Lapse.Framed (incl_slab incl_over setting_A setting_box setting_ds setting_value)
open ReferenceLapse (one_le_sobolev)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {Λ L S m s b c e : ℝ}

/-! ### The arrays -/

section Arrays

variable (B : Framed s)

/-- The array (B5) with the entries `∑_j (A_j)_{αβ} e_j (A_i)_{γδ}`. -/
def transportArray (a : Pair × (Fin 3 × Pair)) (z : ChartPoint) : ℝ :=
  ∑ j : Fin 3, B.pairs (j,a.1) z * B.ds (B.pairs a.2) j z

/-- The array (B9) with the entries `e_iφ e_jψ - e_jφ e_iψ` for `φ = (A_l)_{αβ}` and
`ψ = (A_m)_{γδ}`. -/
def nullArray (a : (Fin 3 × Fin 3) × (Fin 3 × Pair) × (Fin 3 × Pair)) (z : ChartPoint) : ℝ :=
  B.ds (B.pairs a.2.1) a.1.1 z * B.ds (B.pairs a.2.2) a.1.2 z -
    B.ds (B.pairs a.2.1) a.1.2 z * B.ds (B.pairs a.2.2) a.1.1 z

/-- The array (B10) with the entries `∑_l e_j (A_l)_{αβ} e_l (A_i)_{γδ}` at the labels `(j,i)`. -/
def crossArray (a : (Fin 3 × Fin 3) × Pair × Pair) (z : ChartPoint) : ℝ :=
  ∑ l : Fin 3, B.ds (B.pairs (l,a.2.1)) a.1.1 z * B.ds (B.pairs (a.1.2,a.2.2)) l z

theorem transportArray_smooth (a : Pair × (Fin 3 × Pair)) :
    ContDiffOn ℝ ∞ (transportArray B a) (slab s) :=
  .sum fun j _ => (B.pairs_smooth _).mul (B.ds_smooth (B.pairs_smooth _) j)

theorem nullArray_smooth (a : (Fin 3 × Fin 3) × (Fin 3 × Pair) × (Fin 3 × Pair)) :
    ContDiffOn ℝ ∞ (nullArray B a) (slab s) :=
  ((B.ds_smooth (B.pairs_smooth _) _).mul (B.ds_smooth (B.pairs_smooth _) _)).sub
    ((B.ds_smooth (B.pairs_smooth _) _).mul (B.ds_smooth (B.pairs_smooth _) _))

theorem crossArray_smooth (a : (Fin 3 × Fin 3) × Pair × Pair) :
    ContDiffOn ℝ ∞ (crossArray B a) (slab s) :=
  .sum fun l _ => (B.ds_smooth (B.pairs_smooth _) _).mul (B.ds_smooth (B.pairs_smooth _) l)

/-! ### Mixed entries and independent pairs -/

private theorem abs_sign (α : Fin 4) : |sign α| = 1 := by
  rcases (mul_self_eq_one_iff (a := sign α)).mp (sign_mul α) with h | h <;> rw [h]
  · exact abs_one
  · rw [abs_neg,abs_one]

/-- A mixed entry is a multiple of modulus at most one of an independent lowered entry, with the
same factor for all spatial directions. The factor of a diagonal entry is zero. -/
theorem entry_pair (α β : Fin 4) : ∃ (σ : ℝ) (κ : Pair), |σ| ≤ 1 ∧
    ∀ i : Fin 3, ∀ y ∈ slab s, B.A i.succ y α β = σ * B.pairs (i,κ) y := by
  rcases lt_trichotomy α β with h | h | h
  · exact ⟨sign α,⟨(α,β),h⟩,(abs_sign α).le,fun i y _ => B.entry_sign i.succ α β y⟩
  · subst h
    refine ⟨0,⟨(0,1),by decide⟩,by rw [abs_zero]; exact zero_le_one,fun i y hy => ?_⟩
    rw [B.entry_sign,B.conn_diag hy,mul_zero,zero_mul]
  · refine ⟨-sign α,⟨(β,α),h⟩,by rw [abs_neg]; exact (abs_sign α).le,fun i y hy => ?_⟩
    rw [B.entry_sign,B.conn_skew hy,neg_mul,mul_neg]
    rfl

end Arrays

section Transfer

variable {B : Framed s} {hm : B.Maximal} {α β : Fin 4} {σ : ℝ} {κ : Pair}

theorem spatialEntry_slab (h : ∀ i : Fin 3, ∀ y ∈ slab s, B.A i.succ y α β = σ * B.pairs (i,κ) y)
    (i : Fin 3) : spatialEntry (Framed.setting hm) α β i = (fun y => σ * B.pairs (i,κ) y) ∘ incl :=
  funext fun q => (congrArg (fun U : Mat => U α β) (setting_A i.succ q)).trans (h i _ (incl_slab q))

theorem spatialEntry_deriv (h : ∀ i : Fin 3, ∀ y ∈ slab s, B.A i.succ y α β = σ * B.pairs (i,κ) y)
    (i j : Fin 3) (q : B.times × Angular.Space) :
    (Framed.setting hm).d (spatialEntry (Framed.setting hm) α β i) q j =
      σ * B.ds (B.pairs (i,κ)) j (incl q) := by
  rw [spatialEntry_slab h i,setting_ds q (contDiffOn_const.mul (B.pairs_smooth _)),
    B.ds_const_mul (B.pairs_smooth _) (incl_slab q)]

/-! ### Functions with a bound in the dual norm -/

variable (B) in
/-- The functions on the manifold which are restrictions of functions on the closed slab with the
bound `c` in the dual norm. -/
def dualMembers (c : ℝ) : Set (B.times × Angular.Space → ℝ) :=
  {f | ∃ G, DualBound B.toFields G c ∧ f = G ∘ incl}

theorem dualMembers_mono (h : c ≤ e) : dualMembers B c ⊆ dualMembers B e :=
  fun _ ⟨G,hG,he⟩ => ⟨G,hG.weaken h,he⟩

/-- A list of at most `N` such functions with coefficients of modulus at most `e`. -/
theorem dual_lists (hc : 0 ≤ c) (he : 0 ≤ e) {N : ℕ} {f : B.times × Angular.Space → ℝ}
    (h : f ∈ lists (dualMembers B c) N e) : f ∈ dualMembers B (N * e * c) := by
  obtain ⟨r,hr,a,u,hu,ha,rfl⟩ := mem_lists.mp h
  choose G hG hu using hu
  refine ⟨fun y => ∑ h, a h * G h y,(DualBound.sum B.metricFamily fun h =>
    (hG h).scale B.metricFamily (a h)).weaken ?_,funext fun q => ?_⟩
  · refine (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (ha h) hc).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (mul_nonneg he hc)
  · exact Finset.sum_congr rfl fun h _ => congrArg (a h * ·) (congrFun (hu h) q)

/-- A multiple of modulus at most one of a function with a bound. -/
theorem dual_multiple {G : ChartPoint → ℝ} {f : B.times × Angular.Space → ℝ} {τ : ℝ}
    (hG : DualBound B.toFields G c) (hσ : |σ| ≤ 1) (hτ : |τ| ≤ 1)
    (h : ∀ q, f q = σ * τ * G (incl q)) : f ∈ dualMembers B c := by
  refine ⟨fun y => σ * τ * G y,(hG.scale B.metricFamily (σ * τ)).weaken ?_,funext h⟩
  refine mul_le_of_le_one_left hG.nonneg ?_
  rw [abs_mul]
  exact mul_le_one₀ hσ (abs_nonneg _) hτ

end Transfer

/-! ### The three kinds of terms -/

section Terms

variable (D : LowForcingData Λ L S m)

/-- The bootstrap bounds of the principal products. -/
theorem null_dual (hb : 0 ≤ b) (h₅ : D.bulk (transportArray D.toFramed) ≤ ENNReal.ofReal b)
    (h₉ : D.mixedArrayDual (nullArray D.toFramed) ≤ ENNReal.ofReal b)
    (h₁₀ : D.mixedArrayDual (crossArray D.toFramed) ≤ ENNReal.ofReal b)
    {F : D.times × Angular.Space → ℝ} (hF : F ∈ nullProducts D.setting) :
    F ∈ dualMembers D.toFramed ((1 + √3 * sobolevFactor Λ ^ 3) * (√2 * b)) := by
  have hB := D.toFramed.metricFamily
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev D.one_le_Λ
  have hc : b ≤ (1 + √3 * sobolevFactor Λ ^ 3) * (√2 * b) := by
    have h₂ : 1 ≤ 1 + √3 * sobolevFactor Λ ^ 3 := le_add_of_nonneg_right (by positivity)
    have h₃ : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
    exact (le_mul_of_one_le_left hb h₃).trans (le_mul_of_one_le_left (by positivity) h₂)
  rcases hF with (⟨α,β,γ,δ,i,l,rfl⟩ | ⟨α,β,γ,δ,i,l,rfl⟩) | ⟨α,β,γ,δ,i,j,l,u,rfl⟩ <;>
    obtain ⟨σ,κ,hσ,h⟩ := entry_pair D.toFramed α β <;>
    obtain ⟨τ,ρ,hτ,h'⟩ := entry_pair D.toFramed γ δ
  · have hG := MixedBound.entry (fun a => (transportArray_smooth D.toFramed a).continuousOn)
      (by positivity) (D.bulk_mixed (fun a => (transportArray_smooth D.toFramed a).continuousOn) h₅)
      (κ,(l,ρ))
    refine dual_multiple (D.dual_frame (transportArray_smooth D.toFramed _) hG i) hσ hτ fun q => ?_
    have he : (fun q => ∑ n, spatialEntry D.setting α β n q *
        D.setting.d (spatialEntry D.setting γ δ l) q n) =
          (fun y => σ * τ * transportArray D.toFramed (κ,(l,ρ)) y) ∘ incl := by
      funext q
      change _ = σ * τ * ∑ n : Fin 3, _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show D.setting.d (spatialEntry D.setting γ δ l) q n = _ from spatialEntry_deriv h' l n q,
        show spatialEntry D.setting α β n = _ from spatialEntry_slab h n]
      change σ * D.pairs (n,κ) (incl q) * _ = _
      ring
    rw [he]
    exact (setting_ds q (contDiffOn_const.mul (transportArray_smooth D.toFramed _)) i).trans
      (D.ds_const_mul (transportArray_smooth D.toFramed _) (incl_slab q) (σ * τ) i)
  · refine dual_multiple (DualBound.weaken
      ⟨(crossArray_smooth D.toFramed ((i,l),(κ,ρ))).continuousOn,hb,
        (hB.mixedDual_entry_le _ _).trans h₁₀⟩ hc) hσ hτ fun q => ?_
    change _ = σ * τ * ∑ n : Fin 3, _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show D.setting.d (spatialEntry D.setting α β n) q i = _ from spatialEntry_deriv h n i q,
      show D.setting.d (spatialEntry D.setting γ δ l) q n = _ from spatialEntry_deriv h' l n q]
    ring
  · refine dual_multiple (DualBound.weaken
      ⟨(nullArray_smooth D.toFramed ((i,j),((u,κ),(l,ρ)))).continuousOn,hb,
        (hB.mixedDual_entry_le _ _).trans h₉⟩ hc) hσ hτ fun q => ?_
    have h₂ (n : Fin 3) : D.setting.d (spatialEntry D.setting α β u) q n =
        σ * D.ds (D.pairs (u,κ)) n (incl q) := spatialEntry_deriv h u n q
    have h₃ (n : Fin 3) : D.setting.d (spatialEntry D.setting γ δ l) q n =
        τ * D.ds (D.pairs (l,ρ)) n (incl q) := spatialEntry_deriv h' l n q
    rw [h₂,h₂,h₃,h₃,nullArray]
    ring

private theorem factor_one (D : LowForcingData Λ L S m) : 1 ≤ 2*L + sobolevFactor Λ := by
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev D.one_le_Λ
  have h₂ := D.one_le_L
  linarith

/-- The derivatives of the members of the divergence table. -/
theorem divergence_dual {u : D.times × Angular.Space → ℝ}
    (hu : u ∈ D.setting.family CurlClasses.divergence) (j : Fin 3) :
    (fun p => D.setting.d u p j) ∈ dualMembers D.toFramed
      ((1 + √3 * sobolevFactor Λ ^ 3) * ((2*L + sobolevFactor Λ)^3 * m^2)) := by
  obtain ⟨i,rfl⟩ := hu
  refine ⟨D.ds (D.value CurlClasses.divergence i) j,D.dual_frame (D.value_smooth _ i)
    (D.curl_factors.divergence_family D.time (factor_one D) D.small i) j,funext fun q => ?_⟩
  rw [show D.setting.value CurlClasses.divergence i = _ from setting_value D.maximal _ i]
  exact setting_ds q (D.value_smooth _ i) j

/-- The members of the other table. -/
theorem source_dual {u : D.times × Angular.Space → ℝ}
    (hu : u ∈ D.setting.family CurlClasses.source) : u ∈ dualMembers D.toFramed
      (sobolevFactor Λ ^ 2 * ((2*L + sobolevFactor Λ)^3 * m^2)) := by
  obtain ⟨i,rfl⟩ := hu
  exact ⟨D.value CurlClasses.source i,D.dual_source (D.value_smooth _ i)
    (D.curl_factors.source_family D.time (factor_one D) D.small i),setting_value D.maximal _ i⟩

end Terms

/-! ### The estimate -/

section Sign

theorem box_smul_algebra {R : Type*} [CommRing R] [Algebra ℝ R] (E : Connection.FrameAlgebra R)
    (c : ℝ) (f : R) : E.box (c • f) = c • E.box f := by
  simp only [E.box_split,E.lap_apply,Derivation.map_smul,mul_smul_comm,smul_add,smul_sub,smul_neg,
    Finset.smul_sum]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The wave operator commutes with real factors. -/
theorem box_const_mul (C : Setting I g t) {f : M → ℝ} (hf : SmoothScalar I f) (c : ℝ) (p : M) :
    C.box (fun q => c * f q) p = c * C.box f p := by
  have h := congrArg (ev I p) (box_smul_algebra C.algebra c ⟨f,hf⟩)
  rw [map_smul,C.ev_box,C.ev_box] at h
  exact h

end Sign

/-- The factor of `b` for a single term of the expansion. -/
def termCost (Λ L : ℝ) : ℝ :=
  ((1 + √3 * sobolevFactor Λ ^ 3) * √2 + sobolevFactor Λ ^ 2) * (2*L + sobolevFactor Λ)^3

theorem one_le_termCost (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) : 1 ≤ termCost Λ L := by
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev hΛ
  have h₂ : 1 ≤ 1 + √3 * sobolevFactor Λ ^ 3 := le_add_of_nonneg_right (by positivity)
  have h₃ : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ (by linarith))
  exact (one_le_mul_of_one_le_of_one_le h₂ h₃).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- The lowered curl entries are smooth on the closed slab. -/
theorem loweredCurl_smooth (B : Framed s) (l : Fin 3) (α β : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => B.loweredCurl l z α β) (slab s) := by
  change ContDiffOn ℝ ∞ (fun z => ∑ j : Fin 3, ∑ p : Fin 3,
    WeylArray.epsilon l j p * B.ds (B.conn p.succ α β) j z) (slab s)
  exact .sum fun j _ => .sum fun _ _ => contDiffOn_const.mul (B.ds_smooth (B.conn_smooth _ _ _) j)

/-- The lowered curl entries are the signed curl entries of the setting up to the sign of the first
internal index. -/
theorem loweredCurl_setting {B : Framed s} {hm : B.Maximal} (l : Fin 3) (α β : Fin 4) :
    (fun z => B.loweredCurl l z α β) ∘ incl =
      fun q => sign α * (Framed.setting hm).signedCurl l q α β := by
  funext q
  change ∑ j : Fin 3, ∑ p : Fin 3,
    WeylArray.epsilon l j p * B.ds (B.conn p.succ α β) j (incl q) = _
  rw [Setting.signedCurl,Matrix.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h₁ : B.ds (B.conn p.succ α β) j (incl q) =
      sign α * B.ds (fun y => B.A p.succ y α β) j (incl q) :=
    B.ds_const_mul (B.A_smooth p.succ α β) (incl_slab q) (sign α) j
  have h₂ : (Framed.setting hm).dMat j.succ ((Framed.setting hm).A p.succ) q α β =
      B.ds (fun y => B.A p.succ y α β) j (incl q) := by
    refine Eq.trans ?_ (setting_ds (hm := hm) q (B.A_smooth p.succ α β) j)
    exact congrArg (fun f => (Framed.setting hm).d f q j)
      (funext fun q => congrArg (fun U : Mat => U α β) (setting_A p.succ q))
  rw [Matrix.smul_apply,h₂,smul_eq_mul,h₁]
  ring

/-- The explicit bound of the curl source. -/
theorem curl_dualBound (D : LowForcingData Λ L S m) (hb : m^2 ≤ b)
    (h₅ : D.bulk (transportArray D.toFramed) ≤ ENNReal.ofReal b)
    (h₉ : D.mixedArrayDual (nullArray D.toFramed) ≤ ENNReal.ofReal b)
    (h₁₀ : D.mixedArrayDual (crossArray D.toFramed) ≤ ENNReal.ofReal b)
    (l : Fin 3) (α β : Fin 4) : DualBound D.toFields
      (D.box fun z => D.loweredCurl l z α β) (122292 * termCost Λ L * b) := by
  have hb₀ : 0 ≤ b := (sq_nonneg m).trans hb
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev D.one_le_Λ
  have h₃ : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hF : 1 ≤ (2*L + sobolevFactor Λ)^3 := one_le_pow₀ (factor_one D)
  have hX : 0 ≤ 1 + √3 * sobolevFactor Λ ^ 3 := by positivity
  have hT : 0 ≤ termCost Λ L := zero_le_one.trans (one_le_termCost D.one_le_Λ D.one_le_L)
  have c₁ : (1 + √3 * sobolevFactor Λ ^ 3) * ((2*L + sobolevFactor Λ)^3 * m^2) ≤
      termCost Λ L * b := by
    rw [termCost,mul_assoc (_ + _)]
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
      (by positivity)
    exact (le_mul_of_one_le_right hX h₃).trans (le_add_of_nonneg_right (sq_nonneg _))
  have c₂ : sobolevFactor Λ ^ 2 * ((2*L + sobolevFactor Λ)^3 * m^2) ≤ termCost Λ L * b := by
    rw [termCost,mul_assoc (_ + _)]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity) (by positivity)
  have c₃ : (1 + √3 * sobolevFactor Λ ^ 3) * (√2 * b) ≤ termCost Λ L * b := by
    rw [termCost,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hb₀
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_mul_of_one_le_right (by positivity) hF)
  have H := expansion_lists (C := D.setting) (Q := dualMembers D.toFramed (termCost Λ L * b))
    (K₁ := 1) (K₂ := 1) (K₃ := 1) D.setting_vacuum D.setting_coulomb
    (fun u hu j => Listed.of_mem (dualMembers_mono c₁ (divergence_dual D hu j)))
    (fun u hu => Listed.of_mem (dualMembers_mono c₂ (source_dual D hu)))
    (fun u hu => Listed.of_mem (dualMembers_mono c₃ (null_dual D hb₀ h₅ h₉ h₁₀ hu))) l α β
  obtain ⟨G,hG,he⟩ := dual_lists (mul_nonneg hT hb₀) (by norm_num) (Listed.smul (b' := 4) H (sign α)
    (by rw [abs_sign,one_mul]))
  refine (hG.weaken (le_of_eq (by norm_num [mul_assoc]))).congr fun y hy => ?_
  obtain ⟨q,rfl⟩ : ∃ q, incl q = y := ⟨D.over y,incl_over hy⟩
  refine Eq.trans ?_ (congrFun he q)
  rw [← setting_box (hm := D.maximal) (loweredCurl_smooth D.toFramed l α β),loweredCurl_setting]
  exact box_const_mul D.setting (D.setting.smooth_signedCurl l α β) (sign α) q

/-- **Lemma** `st:fd171-2:curl`. For `Λ, L ≥ 1` there is a constant `C ≥ 1` with the following
property. On a product with low forcing data at `(Λ,L)` of size `m` let `b ≥ m²`. If the array (B5)
is bounded by `b` in `L²(dV)` and the arrays (B9) and (B10) are bounded by `b` in the scalar
gradient dual, with all free indices as labels, then the wave operator of each lowered entry of the
ordered curl `∑ ε_{ljp} e_j A_p` is bounded by `C b` in the gradient dual. -/
theorem signed_curl_dual (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m b : ℝ} (D : LowForcingData Λ L S m), m^2 ≤ b →
      D.bulk (transportArray D.toFramed) ≤ ENNReal.ofReal b →
      D.mixedArrayDual (nullArray D.toFramed) ≤ ENNReal.ofReal b →
      D.mixedArrayDual (crossArray D.toFramed) ≤ ENNReal.ofReal b →
      ∀ (l : Fin 3) (α β : Fin 4),
        D.mixedDual (D.box fun z => D.loweredCurl l z α β) ≤ ENNReal.ofReal (C*b) := by
  refine ⟨122292 * termCost Λ L,?_,fun D hb h₅ h₉ h₁₀ l α β =>
    (curl_dualBound D hb h₅ h₉ h₁₀ l α β).le⟩
  linarith [one_le_termCost hΛ hL]

end Curvature.Recovery.ForcingClasses
