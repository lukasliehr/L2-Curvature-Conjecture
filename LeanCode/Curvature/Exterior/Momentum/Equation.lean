import Curvature.Exterior.Momentum.Cross
import Curvature.Exterior.Momentum.Partition
import Curvature.Exterior.Momentum.Rays

/-!
# Evolution of one differentiated ray

For `st:fd094-2:higher-momentum`, the velocity equation uses the
mixed Hamiltonian identity only in its leading term. In the force
equation every partition carries the small factor.
-/

open Filter Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Momentum

open Angular (Space)
open RoundJets (W Index omega)
open PhysicalRays (Family Rays)
open ScaledPhase (Pair B D M)
open Optical.JetProducts (jet term)

set_option synthInstance.maxSize 3072

variable {Λ R R₀ S t s L H ε K : ℝ} {d : ScaledPhase Λ R R₀ S}
    {X P : Family} {c : Index} {w : W} {j m : ℕ}

def Symbols (d : ScaledPhase Λ R R₀ S) (m : ℕ) (H ε : ℝ) : Prop :=
  ∀ t ∈ d.J, ∀ z : Pair, z.fst ∈ D → z.snd ∈ M →
    jet m (d.velocity t) z ≤ H ∧ jet m (d.force t) z ≤ H*ε

theorem force_bound {z : Pair} (hW : jet 1 (d.force t) z ≤ L*ε) (a b : Space) :
    ‖fderiv ℝ (d.force t) z (WithLp.toLp 2 (a,b))‖ ≤ L*ε*(‖a‖+‖b‖) := by
  have hh : ‖fderiv ℝ (d.force t) z‖ ≤ L*ε := by
    rw [← norm_iteratedFDeriv_one]
    exact (term le_rfl).trans hW
  refine ((fderiv ℝ (d.force t) z).le_of_opNorm_le hh _).trans
    (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans hh))
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖^2 + ‖b‖^2 ≤ _
  nlinarith only [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

theorem equation_bounds {Z : W → Pair} (hZ : ContDiffAt ℝ ∞ Z w)
    (ht : t ∈ d.J) (hx : (Z w).fst ∈ D) (hp : (Z w).snd ∈ M)
    (h₁ : Symbols d 1 L ε) (h₂ : Symbols d m H ε)
    (hj : 0 < j) (hm : j ≤ m) (hK : 1 ≤ K)
    (hlower : ∀ k, 0 < k → k < j → ‖iteratedFDeriv ℝ k Z w‖ ≤ K)
    {u : Fin j → W} (hu : ∀ i, ‖u i‖ ≤ 1) {a b : Space}
    (he : iteratedFDeriv ℝ j Z w u = WithLp.toLp 2 (a,b)) :
    ‖iteratedFDeriv ℝ j (d.velocity t ∘ Z) w u‖ ≤
      L*ε*‖a‖ + L*‖b‖ + remainder j H K ∧
    ‖iteratedFDeriv ℝ j (d.force t ∘ Z) w u‖ ≤
      ε*(L*(‖a‖ + ‖b‖) + remainder j H K) := by
  have hz := ScaledPhase.M_ne hp
  obtain ⟨_,hv,hw⟩ := d.symbols_smooth ht hz
  obtain ⟨hV,hW⟩ := h₁ t ht _ hx hp
  obtain ⟨hV',hW'⟩ := h₂ t ht _ hx hp
  constructor
  · refine (split_bound hj hm hv hZ hK hV' hlower hu).trans ?_
    rw [he]
    exact add_le_add (velocity_bound ht hz hV hW a b) le_rfl
  · refine (split_bound hj hm hw hZ hK hW' hlower hu).trans ?_
    rw [he]
    exact (add_le_add (force_bound hW a b) le_rfl).trans_eq (by unfold remainder; ring)

def variation (X : Family) (c : Index) (w : W) (u : Fin j → W) (t : ℝ) :=
  iteratedFDeriv ℝ j (path X c t) w u

theorem continuous_variation {A : Family}
    (h : ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)))
      𝓘(ℝ,Space) ∞ A (Icc 0 s ×ˢ B ×ˢ univ)) (hw : w ∈ domain) (c : Index) (u : Fin j → W) :
    ContinuousOn (variation A c w u) (Icc 0 s) :=
  continuous_parameter open_domain (path_smooth h c) hw u

theorem evolution (h : Rays d s L ε X P) (hs : s ∈ d.J) (hw : w ∈ domain)
    (h₁ : Symbols d 1 L ε) (h₂ : Symbols d m H ε)
    (hj : 0 < j) (hm : j ≤ m) (hK : 1 ≤ K)
    (hlower : ∀ k, 0 < k → k < j → ∀ r ∈ Icc 0 s,
      ‖iteratedFDeriv ℝ k (state X P c r) w‖ ≤ K)
    {u : Fin j → W} (hu : ∀ i, ‖u i‖ ≤ 1) (ht : t ∈ Ioo 0 s) :
    ∃ a b, HasDerivAt (variation X c w u) a t ∧ HasDerivAt (variation P c w u) b t ∧
      ‖a‖ ≤ L*ε*‖variation X c w u t‖ + L*‖variation P c w u t‖ + remainder j H K ∧
      ‖b‖ ≤ ε*(L*(‖variation X c w u t‖ + ‖variation P c w u t‖) + remainder j H K) := by
  have ht' := Ioo_subset_Icc_self ht
  have htJ : t ∈ d.J := ⟨ht'.1,ht'.2.trans hs.2⟩
  have hx := (path_smooth h.smoothX c).mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hp := (path_smooth h.smoothP c).mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hd (y : W) (hy : y ∈ domain) := h.evolution t ht' _ hy.1 (omega c y.snd)
  have hn := Icc_mem_nhds ht.1 ht.2
  have hdx := derivative_parameter isOpen_Ioo open_domain hx ht hw
    (g := d.velocity t ∘ state X P c t) (fun y hy => (hd y hy).1.hasDerivAt hn) u
  have hdp := derivative_parameter isOpen_Ioo open_domain hp ht hw
    (g := d.force t ∘ state X P c t) (fun y hy => (hd y hy).2.hasDerivAt hn) u
  exact ⟨_,_,hdx,hdp,equation_bounds (state_at (c := c) h ht' hw) htJ
    (h.position t ht' _ hw.1 _) (h.in_M ht' hw.1 _) h₁ h₂ hj hm hK
    (fun k hk hkj => hlower k hk hkj t ht') hu (state_jet h ht' hw u)⟩

end Curvature.Exterior.Momentum
