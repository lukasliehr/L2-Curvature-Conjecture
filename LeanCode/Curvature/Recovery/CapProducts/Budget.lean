import Curvature.Recovery.BoundedLists
import Curvature.Recovery.Lengths
import Curvature.Recovery.Lists.Algebra

/-!
# Linear combinations with a coefficient budget

Calculus for Definition `st:fd177-1:products` and Lemma `st:fd177-1:component-products`. An element
has the budget `K` over a set when it is a finite linear combination of members of the set whose
absolute coefficients have sum at most `K`. Budgets add in sums, multiply in products and are kept
by linear maps. An array has a representation with budget `N` when its components are such
combinations and all absolute coefficients together have sum at most `N`.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section

namespace Curvature.Recovery.CapProducts

open DivCurl (arrayNorm arrayNorm_nonneg)

/-- A finite sum of real multiples of members of `S` with absolute coefficient sum at most `K`. -/
def Combo {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) (K : ℝ) (x : V) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (u : Fin n → V), (∀ h, u h ∈ S) ∧ ∑ h, |c h| ≤ K ∧
    x = ∑ h, c h • u h

namespace Combo

section Module

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [Fintype ι]
  {S S' : Set V} {T : Set W} {K K' : ℝ} {x y : V}

theorem nonneg (h : Combo S K x) : 0 ≤ K := by
  obtain ⟨n,c,u,-,hc,-⟩ := h
  exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hc

theorem of_fintype (c : ι → ℝ) (u : ι → V) (hu : ∀ i, u i ∈ S) (hc : ∑ i, |c i| ≤ K) :
    Combo S K (∑ i, c i • u i) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,c ∘ e,u ∘ e,fun h => hu _,?_,?_⟩
  · exact (e.sum_comp fun i => |c i|).trans_le hc
  · exact (e.sum_comp fun i => c i • u i).symm

theorem mono (h : Combo S K x) (hS : S ⊆ S') (hK : K ≤ K') : Combo S' K' x := by
  obtain ⟨n,c,u,hu,hc,hx⟩ := h
  exact ⟨n,c,u,fun i => hS (hu i),hc.trans hK,hx⟩

theorem of_mem (h : x ∈ S) : Combo S 1 x :=
  ⟨1,fun _ => 1,fun _ => x,fun _ => h,by simp,by simp⟩

theorem zero (hK : 0 ≤ K) : Combo S K (0 : V) :=
  ⟨0,Fin.elim0,Fin.elim0,fun h => h.elim0,by simpa using hK,by simp⟩

theorem sum {k : ι → ℝ} {f : ι → V} (h : ∀ i, Combo S (k i) (f i)) (hK : ∑ i, k i ≤ K) :
    Combo S K (∑ i, f i) := by
  choose n c u hu hc hx using h
  have hs := of_fintype (S := S) (K := K) (fun a : Σ i, Fin (n i) => c a.1 a.2)
    (fun a => u a.1 a.2) (fun a => hu a.1 a.2) (by
      rw [Fintype.sum_sigma]
      exact (Finset.sum_le_sum fun i _ => hc i).trans hK)
  rw [Fintype.sum_sigma] at hs
  simpa only [← hx] using hs

theorem sum_const {k : ℝ} {f : ι → V} (h : ∀ i, Combo S k (f i)) :
    Combo S (Fintype.card ι * k) (∑ i, f i) :=
  sum h (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

theorem smul (h : Combo S K x) (c : ℝ) : Combo S (|c| * K) (c • x) := by
  obtain ⟨n,a,u,hu,ha,rfl⟩ := h
  refine ⟨n,fun i => c * a i,u,hu,?_,?_⟩
  · simp only [abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg c)
  · simp only [Finset.smul_sum,mul_smul]

theorem neg (h : Combo S K x) : Combo S K (-x) := by
  have h' := h.smul (-1)
  rwa [abs_neg,abs_one,one_mul,neg_one_smul] at h'

theorem add (h : Combo S K x) (h' : Combo S K' y) : Combo S (K + K') (x + y) := by
  have hs := sum (S := S) (K := K + K') (k := ![K,K']) (f := ![x,y])
    (by rw [Fin.forall_fin_two]; exact ⟨h,h'⟩) (by simp)
  simpa using hs

theorem sub (h : Combo S K x) (h' : Combo S K' y) : Combo S (K + K') (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

/-- Substitution of combinations for the members of a combination. -/
theorem bind {φ : V → W} (hφ : ∀ (n : ℕ) (c : Fin n → ℝ) (u : Fin n → V), (∀ h, u h ∈ S) →
    φ (∑ h, c h • u h) = ∑ h, c h • φ (u h)) (h : Combo S K x) (hK' : 0 ≤ K')
    (hT : ∀ u ∈ S, Combo T K' (φ u)) : Combo T (K * K') (φ x) := by
  obtain ⟨n,c,u,hu,hc,rfl⟩ := h
  rw [hφ n c u hu]
  refine sum (fun i => (hT _ (hu i)).smul (c i)) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc hK'

theorem linear (φ : V →ₗ[ℝ] W) (h : Combo S K x) (hK' : 0 ≤ K')
    (hT : ∀ u ∈ S, Combo T K' (φ u)) : Combo T (K * K') (φ x) :=
  h.bind (φ := φ) (fun n c u _ => by simp only [map_sum,map_smul]) hK' hT

theorem trans (h : Combo S K x) (hK' : 0 ≤ K') (hT : ∀ u ∈ S, Combo S' K' u) :
    Combo S' (K * K') x := h.linear LinearMap.id hK' hT

theorem map (φ : V →ₗ[ℝ] W) (h : Combo S K x) (hT : ∀ u ∈ S, φ u ∈ T) : Combo T K (φ x) := by
  have h' := h.linear φ zero_le_one fun u hu => of_mem (hT u hu)
  rwa [mul_one] at h'

theorem of_listed {N : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : Listed S N b x) : Combo S (N * b) x := by
  obtain ⟨q,c,u,hq,hc,hu,hx⟩ := h
  refine ⟨q,c,u,hu,(Finset.sum_le_sum fun h _ => hc h).trans ?_,hx⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hb

theorem mem_span (h : Combo S K x) : x ∈ Submodule.span ℝ S := by
  obtain ⟨n,c,u,hu,-,rfl⟩ := h
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hu i))

end Module

theorem mul {B : Type*} [CommRing B] [Algebra ℝ B] {S S' : Set B} {K K' : ℝ} {x y : B}
    (h : Combo S K x) (h' : Combo S' K' y) : Combo (S * S') (K * K') (x * y) := by
  obtain ⟨n,c,u,hu,hc,rfl⟩ := h
  obtain ⟨n',c',u',hu',hc',rfl⟩ := h'
  have hs := of_fintype (S := S * S') (K := K * K') (fun a : Fin n × Fin n' => c a.1 * c' a.2)
    (fun a => u a.1 * u' a.2) (fun a => mul_mem_mul (hu a.1) (hu' a.2)) (by
      rw [Fintype.sum_prod_type]
      simp only [abs_mul,← Finset.mul_sum,← Finset.sum_mul]
      exact mul_le_mul hc hc' (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hc))
  rw [Fintype.sum_prod_type] at hs
  rw [Finset.sum_mul_sum]
  simpa only [smul_mul_smul_comm] using hs

theorem of_lists {Z : Type*} {S : Set (Z → ℝ)} {N : ℕ} {b : ℝ} (hb : 0 ≤ b) {f : Z → ℝ}
    (h : f ∈ lists S N b) : Combo S (N * b) f := of_listed hb (mem_lists_iff.mp h)

/-- Composition with a map, for instance the restriction to a cap. -/
theorem restrict {Z Z' : Type*} {S : Set (Z → ℝ)} {K : ℝ} {f : Z → ℝ} (h : Combo S K f)
    (e : Z' → Z) : Combo ((fun u => u ∘ e) '' S) K (f ∘ e) :=
  h.map (LinearMap.funLeft ℝ ℝ e) fun u hu => ⟨u,hu,rfl⟩

end Combo

/-! ### Arrays -/

section Arrays

variable {Z Z' κ κ' : Type*} [Fintype κ] [Fintype κ'] {S S' : Set (Z → ℝ)} {N N' : ℝ}
  {G : Z → κ → ℝ}

/-- The finite scalar array `G` has a representation in the family `S` with budget `N`: each
component is a finite sum of real multiples of members of `S`, and the sum of the absolute
coefficients over all sums and components is at most `N`. -/
def Represented (S : Set (Z → ℝ)) (N : ℝ) (G : Z → κ → ℝ) : Prop :=
  ∃ (n : κ → ℕ) (c : ∀ b, Fin (n b) → ℝ) (u : ∀ b, Fin (n b) → Z → ℝ), (∀ b h, u b h ∈ S) ∧
    (∀ z b, G z b = ∑ h, c b h * u b h z) ∧ ∑ b, ∑ h, |c b h| ≤ N

theorem represented_iff : Represented S N G ↔
    ∃ k : κ → ℝ, (∀ b, Combo S (k b) fun z => G z b) ∧ ∑ b, k b ≤ N := by
  constructor
  · rintro ⟨n,c,u,hu,hG,hN⟩
    refine ⟨fun b => ∑ h, |c b h|,fun b => ⟨n b,c b,u b,hu b,le_rfl,funext fun z => ?_⟩,hN⟩
    rw [hG,Finset.sum_apply]
    rfl
  · rintro ⟨k,hG,hN⟩
    choose n c u hu hc hx using hG
    refine ⟨n,c,u,hu,fun z b => ?_,(Finset.sum_le_sum fun b _ => hc b).trans hN⟩
    have h := congrFun (hx b) z
    rw [Finset.sum_apply] at h
    exact h

namespace Represented

theorem nonneg (h : Represented S N G) : 0 ≤ N := by
  obtain ⟨n,c,u,-,-,hN⟩ := h
  exact (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hN

theorem mono (h : Represented S N G) (hS : S ⊆ S') (hN : N ≤ N') : Represented S' N' G := by
  obtain ⟨n,c,u,hu,hG,h⟩ := h
  exact ⟨n,c,u,fun b i => hS (hu b i),hG,h.trans hN⟩

/-- The same budget for every component. -/
theorem of_entries {k : ℝ} (h : ∀ b, Combo S k fun z => G z b) :
    Represented S (Fintype.card κ * k) G :=
  represented_iff.mpr ⟨fun _ => k,h,by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]⟩

theorem entry (h : Represented S N G) (b : κ) : Combo S N fun z => G z b := by
  obtain ⟨k,hG,hN⟩ := represented_iff.mp h
  exact (hG b).mono Subset.rfl
    ((Finset.single_le_sum (fun b _ => (hG b).nonneg) (Finset.mem_univ b)).trans hN)

/-- Substitution in every component. -/
theorem trans (h : Represented S N G) {k : ℝ} (hk : 0 ≤ k) (hS : ∀ u ∈ S, Combo S' k u) :
    Represented S' (N * k) G := by
  obtain ⟨a,hG,hN⟩ := represented_iff.mp h
  refine represented_iff.mpr ⟨fun b => a b * k,fun b => (hG b).trans hk hS,?_⟩
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hN hk

/-- A subarray, or any relabelling without repetition of components. -/
theorem reindex (h : Represented S N G) {φ : κ' → κ} (hφ : Function.Injective φ) :
    Represented S N fun z b => G z (φ b) := by
  classical
  obtain ⟨k,hG,hN⟩ := represented_iff.mp h
  refine represented_iff.mpr ⟨fun b => k (φ b),fun b => hG (φ b),LE.le.trans ?_ hN⟩
  rw [← Finset.sum_image (f := k) (s := Finset.univ) (g := φ) fun x _ y _ e => hφ e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => (hG b).nonneg

/-- Composition with a map, for instance the restriction to a cap. -/
theorem restrict (h : Represented S N G) (e : Z' → Z) :
    Represented ((fun u => u ∘ e) '' S) N fun z => G (e z) := by
  obtain ⟨k,hG,hN⟩ := represented_iff.mp h
  exact represented_iff.mpr ⟨k,fun b => (hG b).restrict e,hN⟩

end Represented

/-! ### Norms -/

variable [MeasurableSpace Z] {μ : Measure Z} {p : ℝ≥0∞}

/-- The norm of a finite array of linear combinations, `‖G‖_p ≤ ∑ |c_{bv}| ‖g_{bv}‖_p`. -/
theorem norm_combination {τ : κ → Type*} [∀ b, Fintype (τ b)] (hp : 1 ≤ p) (c : ∀ b, τ b → ℝ)
    {u : ∀ b, τ b → Z → ℝ} (hu : ∀ b v, AEStronglyMeasurable (u b v) μ) :
    eLpNorm (fun z => arrayNorm fun b => ∑ v, c b v * u b v z) p μ ≤
      ∑ b, ∑ v, ENNReal.ofReal |c b v| * eLpNorm (u b v) p μ := by
  have h := extended_sum (μ := μ) hp (f := fun z => arrayNorm fun b => ∑ v, c b v * u b v z)
    (a := fun (a : Σ b, τ b) z => ‖c a.1 a.2 * u a.1 a.2 z‖)
    (fun a => ((hu a.1 a.2).const_mul _).norm) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (arrayNorm_nonneg _),Fintype.sum_sigma]
      exact (Strategy.norm_le_sum _).trans
        (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _))
  refine h.trans_eq ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
  rw [eLpNorm_norm]
  have he := eLpNorm_const_smul (c b v) (u b v) p μ
  rw [Real.enorm_eq_ofReal_abs] at he
  exact he

/-- A common bound of the members bounds a represented array by the budget. The map `e` is for
instance the inclusion of a cap. -/
theorem Represented.norm_le {Y : Type*} {S : Set (Y → ℝ)} {G : Y → κ → ℝ} (h : Represented S N G)
    (hp : 1 ≤ p) (e : Z → Y) (hS : ∀ u ∈ S, AEStronglyMeasurable (fun z => u (e z)) μ) {R : ℝ≥0∞}
    (hR : ∀ u ∈ S, eLpNorm (fun z => u (e z)) p μ ≤ R) :
    eLpNorm (fun z => arrayNorm (G (e z))) p μ ≤ ENNReal.ofReal N * R := by
  obtain ⟨n,c,u,hu,hG,hN⟩ := h
  have hs := norm_combination (μ := μ) hp c (u := fun b v z => u b v (e z)) fun b v =>
    hS _ (hu b v)
  have he : (fun z => arrayNorm (G (e z))) =
      fun z => arrayNorm fun b => ∑ v, c b v * u b v (e z) :=
    funext fun z => congrArg arrayNorm (funext fun b => hG (e z) b)
  rw [he]
  calc _ ≤ ∑ b, ∑ v, ENNReal.ofReal |c b v| * R := hs.trans <| Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun v _ => mul_le_mul_right (hR _ (hu b v)) _
    _ = ENNReal.ofReal (∑ b, ∑ v, |c b v|) * R := by
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,Finset.sum_mul]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hN) R

end Arrays

end Curvature.Recovery.CapProducts
