import Curvature.Bel.CurvatureFlux
import Curvature.LowReference.Prefix.CurvatureRegion

/-!
# The densities of the Bel–Robinson current

For `st:fd180-2:curvature`. In a vacuum `Q(T,T,T,T) = |R|²/8` at all points of the closed slab,
`|Q_{i000} x_i| ≤ |x| |R|²/8`, and `Q(ℓ,T,T,T) = |R(·,·,·,ℓ)|²/4` for a null vector `ℓ = T + N`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bel.Region

variable (R : Region) {p : ChartPoint}

/-- The flux density of the current through a null vector, written in any adapted frame. -/
theorem null_density (hp : p ∈ R.O) {e : Basis Slot ℝ ChartPoint}
    (he : Observer.LorentzFrame (R.g p).toBilinForm e 0) (ht : e 0 = R.T p) {N : ChartPoint}
    (ho : R.g p (R.T p) N = 0) (hu : R.g p N N = 1) :
    ∑ i, ∑ j, ∑ k, value (R.curvature p) (e i) (e j) (e k) (R.T p + N) ^ 2 =
      4 * R.P p (R.T p + N) := by
  have H (b : Basis Slot ℝ ChartPoint) (hb : Observer.LorentzFrame (R.g p).toBilinForm b 0)
      (hT : b 0 = R.T p) : R.insertNormSq (fun _ => R.T p + N) p =
        ∑ i, ∑ j, ∑ k, value (R.curvature p) (b i) (b j) (b k) (R.T p + N) ^ 2 := by
    have hf : Observer.OrthoFrame (Observer.form (R.g p).toBilinForm (R.T p)) b := by
      rw [← hT]
      exact hb.ortho
    rw [insertNormSq,hf.contract_eq_sq]
    simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hx : (fun l => b ((Fin.cons i (Fin.cons j (Fin.cons k (Fin.elim0 : Fin 0 → Slot))) :
        Fin 3 → Slot) l)) = ![b i,b j,b k] := by funext l; fin_cases l <;> rfl
    exact congrArg (· ^ 2) ((congrArg _ hx).trans (insertLast_apply _ _ _ _ _))
  obtain ⟨a,ha,hn,ha'⟩ := adapt_normal he (R.symm hp) (N := N) hu (by rw [ht]; exact ho)
  obtain ⟨b,hb,hb',h,hb₀⟩ := orient_frame ha' Region.basis.orientation
  have hT : b 0 = R.T p := hb.trans (ha.trans ht)
  have hl : Null.outgoing b = R.T p + N := by rw [Null.outgoing,hT,hb',hn]
  have hf : Observer.LorentzFrame (R.flat hp).toLinearMap b 0 := h
  rw [← H e he ht,H b h hT,← hl]
  have hc : ∑ i, ∑ j, ∑ k, value (R.curvature p) (b i) (b j) (b k) (Null.outgoing b) ^ 2 =
      ∑ i, ∑ j, ∑ k, Tensor.components b 0 3 (insertLast (R.curvature p) (Null.outgoing b))
        (Fin.elim0,![i,j,k]) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hx : b ∘ ![i,j,k] = ![b i,b j,b k] := by funext l; fin_cases l <;> rfl
    rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,hx,insertLast_apply]
  rw [hc,Null.contracted_eq,Null.contraction_flux (R.curvature_weyl hp) hf hb₀,Null.density,hT,
    ← R.bel_eq hp,R.P_apply]
  rw [(R.bel_pairs hp).exchange (Null.outgoing b),
    (R.bel_pairs hp).second (R.T p) (R.T p) (Null.outgoing b)]

end Curvature.Bel.Region

namespace Curvature.Bel

/-- A single spatial slot can be moved from the last to the first place. -/
theorem part_ends {F : Components} (h : WeylArray.IsWeyl F) (a : Slot) :
    part F F a 0 0 0 = part F F 0 0 0 a := by
  unfold part
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.exchange a j 0 i,h.exchange 0 j 0 i]
  ring

theorem quadratic_ends {F : Components} (h : WeylArray.IsWeyl F) (a : Slot) :
    quadratic F (WeylArray.leftDual F) a 0 0 0 = quadratic F (WeylArray.leftDual F) 0 0 0 a :=
  congrArg₂ (· + ·) (part_ends h a) (part_ends h.dual a)

end Curvature.Bel

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint ChartSpace)
open Connection (sign)
open DivCurl (arrayNorm arrayNorm_sq arrayNorm_nonneg)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {s : ℝ} (B : Framed s) {z : ChartPoint}

/-- The vacuum curvature entries form a Weyl array, at the caps too. -/
theorem frameCurvature_weyl (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s) :
    WeylArray.IsWeyl (B.frameCurvature z) := by
  have h := Bel.vacuum_entries (setting hm).metric (p := B.over z)
    ((setting hm).orthonormal (B.over z)) (setting_vacuum (hm := hm) hv (B.over z))
  convert h using 1
  funext i j k l
  refine Eq.trans ?_ (field_four (B.over z) _ _ _ _).symm
  have hd (i : Fin 4) : dι (B.over z) ((setting hm).frame (B.over z) i) = B.e i z := by
    have h := dι_e (hm := hm) (B.over z) i
    rwa [incl_over hz] at h
  rw [hd,hd,hd,hd,incl_over hz]
  rfl

/-- The energy density `Q(T,T,T,T) = |R|²/8`, at the caps too. -/
theorem belArray_energy (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s) :
    B.belArray z 0 0 0 0 = 1/8 * ∑ a, B.R a z ^ 2 := by
  have h := B.frameCurvature_weyl hv hm hz
  have hl := h.length_sq
  have hs : WeylArray.lengthSq (B.frameCurvature z) = ∑ a, B.R a z ^ 2 := by
    simp only [WeylArray.lengthSq,Fintype.sum_prod_type]
    rfl
  rw [belArray,(Bel.quadratic_components h).1,← hs,hl]
  unfold Bel.energy
  ring

theorem belArray_nonneg (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s) :
    0 ≤ B.belArray z 0 0 0 0 := by
  rw [B.belArray_energy hv hm hz]
  positivity

/-- The components with one spatial slot are bounded by the energy density. -/
theorem belArray_spatial (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s) (x : Fin 3 → ℝ) :
    |∑ i : Fin 3, x i * B.belArray z i.succ 0 0 0| ≤ arrayNorm x * B.belArray z 0 0 0 0 := by
  have h := B.frameCurvature_weyl hv hm hz
  have hc := Bel.quadratic_components h
  rw [belArray,hc.1]
  refine le_of_eq_of_le (congrArg abs (Finset.sum_congr rfl fun i _ => ?_))
    (Bel.dot_flux x (WeylArray.E (B.frameCurvature z)) (WeylArray.H (B.frameCurvature z)))
  rw [Bel.quadratic_ends h,hc.2.1 i]

theorem belCurrent_time (hz : z ∈ slab s) :
    -B.metric z (B.belCurrent z) (B.T z) = B.belArray z 0 0 0 0 := by
  rw [← B.e_zero hz,B.belCurrent_frame hz,neg_neg]

/-- The current paired with a null vector `ℓ = T + N` is `|R(·,·,·,ℓ)|²/4`. -/
theorem belCurrent_null (hv : B.Vacuum) (hm : B.Maximal) (hn : ∀ z ∈ slab s, B.n z ≤ 2)
    (hz : z ∈ openSlab s) {N : ChartPoint} (ho : B.metric z (B.T z) N = 0)
    (hu : B.metric z N N = 1) :
    -B.metric z (B.belCurrent z) (B.T z + N) = 1/4 * ∑ a : Fin 4 × Fin 4 × Fin 4,
      B.four z (B.e a.1 z) (B.e a.2.1 z) (B.e a.2.2 z) (B.T z + N) ^ 2 := by
  let R := B.belRegion hv hm hn
  have hz' := openSlab_subset s hz
  have hO : z ∈ R.O := (openShape_O s).ge hz
  have h := R.null_density hO (B.ortho z hz') (B.adapted z hz') ho hu
  have hc := R.curvature_eq hO B.open_metric hz fun _ _ => rfl
  have hF (i j k : Fin 4) : Bel.value (R.curvature z) (B.frame z i) (B.frame z j) (B.frame z k)
      (R.T z + N) = B.four z (B.e i z) (B.e j z) (B.e k z) (B.T z + N) := by
    rw [Bel.value,hc]
    exact B.open_curvature hz _ _ _ _
  have hJ : B.metric z (B.belCurrent z) (B.T z + N) = -R.P z (R.T z + N) := by
    rw [← B.region_current hv hm hn hz]
    exact R.current_pair hO _ _
  simp only [hF] at h
  rw [hJ,neg_neg,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  linarith

/-- The current paired with a spatial vector. -/
theorem belCurrent_apply (φ : ChartPoint →L[ℝ] ℝ) (hφ : φ (B.e 0 z) = 0) :
    φ (B.belCurrent z) = -∑ i : Fin 3, φ (B.e i.succ z) * B.belArray z i.succ 0 0 0 := by
  rw [belCurrent,map_neg,map_sum,Fin.sum_univ_succ]
  simp only [map_smul,hφ,mul_zero,zero_add,Connection.sign_succ,one_mul,smul_eq_mul]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end Curvature.Optical.Lapse.Framed
