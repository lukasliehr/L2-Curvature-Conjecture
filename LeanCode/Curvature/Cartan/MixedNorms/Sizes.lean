import Curvature.Cartan.MixedNorms.Measurable

/-!
# Localized slice sizes on Borel representatives

A size is evaluated on a finite pointwise magnitude. Its value may be
infinite. The endpoint and the two Lorentz sizes are taken on each
slice before computing any norm in time.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Cartan.Mixed

variable {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace J]
    {μ : Measure X} {m n : X → ℝ≥0}

inductive Size
  | lp (p : ℝ≥0∞)
  | weakThree
  | sixTwo

def Size.eval (S : Size) (μ : Measure X) (m : X → ℝ≥0) : ℝ≥0∞ :=
  match S with
  | .lp p => eLpNorm (fun x => (m x : ℝ)) p μ
  | .weakThree => Lorentz.weak μ m 3
  | .sixTwo => Lorentz.two μ m 6

theorem Size.measurable (S : Size) {ν : J → Measure X} (hν : Measurable ν) (hm : Measurable m) :
    Measurable (fun t => S.eval (ν t) m) := by
  cases S with
  | lp p => simpa only [Size.eval,Function.comp_def] using measurable_lp hν (measurable_coe_nnreal_real.comp hm) p
  | weakThree => exact (measurable_lorentz hν hm).2.1
  | sixTwo => exact (measurable_lorentz hν hm).2.2

theorem Size.congr (S : Size) (h : m =ᵐ[μ] n) : S.eval μ m = S.eval μ n := by
  cases S with
  | lp p => exact eLpNorm_congr_ae (g := fun x => (n x : ℝ)) (f := fun x => (m x : ℝ)) (p := p) (h.mono fun _ e => congrArg NNReal.toReal e)
  | weakThree => exact congrFun (Lorentz.weak_congr (h.mono fun _ e => congrArg nnnorm e)) 3
  | sixTwo => exact congrFun (Lorentz.two_congr (h.mono fun _ e => congrArg nnnorm e)) 6

theorem distribution_map {j : Y → X} {ν : Measure Y} (hj : Measurable j)
    (hm : Measurable m) :
    Lorentz.distribution (ν.map j) m = Lorentz.distribution ν (m ∘ j) := by
  funext r
  exact Measure.map_apply hj (measurableSet_lt
    (measurable_const (a := r)) (measurable_coe_nnreal_real.comp hm))

theorem Size.map (S : Size) {j : Y → X} {ν : Measure Y} (hj : Measurable j)
    (hm : Measurable m) : S.eval (ν.map j) m = S.eval ν (m ∘ j) := by
  have he : Lorentz.rearrangement (ν.map j) m = Lorentz.rearrangement ν (m ∘ j) := by
    unfold Lorentz.rearrangement
    rw [distribution_map hj hm]
  cases S with
  | lp p =>
    simpa only [Size.eval,Function.comp_def] using eLpNorm_map_measure (p := p) (μ := ν)
      (measurable_coe_nnreal_real.comp hm).aestronglyMeasurable hj.aemeasurable
  | weakThree => rw [Size.eval,Size.eval,Lorentz.weak,Lorentz.weak,he]
  | sixTwo => rw [Size.eval,Size.eval,Lorentz.two,Lorentz.two,he]

/-- A Borel mask and a Borel magnitude on the original space. -/
structure Version (μ : Measure X) (Ω : Set X) (m : X → ℝ≥0) where
  region : Set X
  magnitude : X → ℝ≥0
  set_measurable : MeasurableSet region
  measurable : Measurable magnitude
  region_eq : Ω =ᵐ[μ] region
  magnitude_eq : m =ᵐ[μ] magnitude

variable {Ω : Set X}

theorem version_exists (hΩ : NullMeasurableSet Ω μ) (hm : NullMeasurable m μ) :
    Nonempty (Version μ Ω m) := by
  obtain ⟨A,_,hA,he⟩ := hΩ.exists_measurable_superset_ae_eq
  obtain ⟨n,hn,hen⟩ := exists_measurable_representative hm
  exact ⟨⟨A,n,hA,hn,he.symm,hen⟩⟩

namespace Version

variable (R : Version μ Ω m)

def masked : X → ℝ≥0 := R.region.indicator R.magnitude

theorem masked_measurable : Measurable R.masked := R.measurable.indicator R.set_measurable

theorem masked_eq : Ω.indicator m =ᵐ[μ] R.masked := by
  filter_upwards [R.region_eq,R.magnitude_eq] with x hx h
  have ha : x ∈ Ω ↔ x ∈ R.region := Iff.of_eq hx
  by_cases hh : x ∈ Ω
  · rw [indicator_of_mem hh,masked,indicator_of_mem (ha.mp hh),h]
  · rw [indicator_of_notMem hh,masked,indicator_of_notMem (mt ha.mpr hh)]

theorem outside_null : ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧
    ∀ x ∉ N, (x ∈ Ω ↔ x ∈ R.region) ∧ m x = R.magnitude x := by
  have h : ∀ᵐ x ∂μ, (x ∈ Ω ↔ x ∈ R.region) ∧ m x = R.magnitude x := by
    filter_upwards [R.region_eq,R.magnitude_eq] with _ hx hy using ⟨Iff.of_eq hx,hy⟩
  obtain ⟨N,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  exact ⟨N,hm,hz,fun x hx => by_contra fun hh => hx (hs hh)⟩

end Version
end Curvature.Cartan.Mixed
