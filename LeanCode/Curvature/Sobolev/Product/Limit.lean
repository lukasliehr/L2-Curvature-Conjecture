import Curvature.Sobolev.Product.Tame

/-!
# Products in the completion

The fourth-order product is Cauchy by the one-sided estimate
on Schwartz functions, with a bound uniform in both factors.
The limit is identified by its continuous representative.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev H4 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Hs.realSpace 4 2 E

theorem four_gt : (↑(2:ℕ):ℝ)/2 < 4 := by norm_num

def uniform (u : H4 E) := ‖Hs.representativeMap four_gt u‖

def third (u : H4 E) := ‖Hs.lower (by norm_num : (3:ℝ) ≤ 4) u.val‖

theorem uniform_le (u : H4 E) : uniform u ≤ c 4 * ‖u‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (Hs.realRepresentative_bound four_gt u)

theorem tame_schwartz (u v : 𝓢(X,E)) :
    ‖Hs.ofRealSchwartz 4 (dot u v)‖ ≤
      uniform (Hs.ofRealSchwartz 4 u) * ‖Hs.ofRealSchwartz 4 v‖ +
      15 * c 2 * ‖Hs.ofRealSchwartz 4 u‖ * third (Hs.ofRealSchwartz 4 v) := by
  have he (x : X) : ‖u x‖ ≤ uniform (Hs.ofRealSchwartz 4 u) := by
    have hh := (Hs.representativeMap four_gt (Hs.ofRealSchwartz 4 u)).norm_coe_le_norm x
    change ‖Hs.realRepresentative _ x‖ ≤ _ at hh
    rwa [represent four_gt] at hh
  have hh := tame_four u v (norm_nonneg _) he
  have h₃ : third (Hs.ofRealSchwartz 4 v) = size 3 v := by
    change ‖Hs.lower _ (Hs.ofSchwartz 4 (Hs.complexify v))‖ = _
    rw [Hs.lower_ofSchwartz,size,Nat.cast_ofNat]
    rfl
  rw [h₃]
  simpa only [size,Nat.cast_ofNat] using! hh

theorem full_schwartz (u v : 𝓢(X,E)) :
    ‖Hs.ofRealSchwartz 4 (dot u v)‖ ≤
      16 * c 2 * ‖Hs.ofRealSchwartz 4 u‖ * ‖Hs.ofRealSchwartz 4 v‖ := by
  have h := coarse (k := 4) (a := 4) (b := 4) le_rfl le_rfl (by decide) u v
  simpa only [size,Nat.cast_ofNat,show (2:ℝ)^4 = 16 by norm_num] using! h

theorem difference (u v u' v' : 𝓢(X,E)) :
    dist (Hs.ofRealSchwartz 4 (dot u v)) (Hs.ofRealSchwartz 4 (dot u' v')) ≤
      16 * c 2 * dist (Hs.ofRealSchwartz 4 u) (Hs.ofRealSchwartz 4 u') * ‖Hs.ofRealSchwartz 4 v‖ +
      16 * c 2 * ‖Hs.ofRealSchwartz 4 u'‖ * dist (Hs.ofRealSchwartz 4 v) (Hs.ofRealSchwartz 4 v') := by
  have he : dot u v - dot u' v' = dot (u-u') v + dot u' (v-v') := by
    rw [dot_sub_left,dot_sub_right,sub_add_sub_cancel]
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← map_sub,he,map_add,← map_sub,← map_sub]
  exact (norm_add_le ..).trans (add_le_add (full_schwartz ..) (full_schwartz ..))

theorem approx (f : H4 E) :
    ∃ u : ℕ → 𝓢(X,E), Tendsto (fun n => Hs.ofRealSchwartz 4 (u n)) atTop (𝓝 f) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (Hs.dense_ofRealSchwartz 4 f)
  choose u hu using hz
  exact ⟨u,by simpa only [hu] using ht⟩

theorem convergent {u v : ℕ → 𝓢(X,E)} {f g : H4 E}
    (hu : Tendsto (fun n => Hs.ofRealSchwartz 4 (u n)) atTop (𝓝 f))
    (hv : Tendsto (fun n => Hs.ofRealSchwartz 4 (v n)) atTop (𝓝 g)) :
    ∃ w : H4 ℝ, Tendsto (fun n => Hs.ofRealSchwartz 4 (dot (u n) (v n))) atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have h₁ : Tendsto (fun q : ℕ × ℕ => q.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (fun q : ℕ × ℕ => q.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hd := ((hu.comp h₁).dist (hu.comp h₂)).const_mul (16*c 2)
  have he := (hu.comp h₂).norm.const_mul (16*c 2)
  have ht := (hd.mul (hv.comp h₁).norm).add (he.mul ((hv.comp h₁).dist (hv.comp h₂)))
  simp only [dist_self,mul_zero,zero_mul,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) fun q => difference (u q.1) (v q.1) (u q.2) (v q.2)

end Curvature.Sobolev.Product
