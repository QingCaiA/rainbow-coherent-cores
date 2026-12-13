import Rainbow.Trail
namespace Rainbow
structure Blade (c : V → V → C) (S : Finset V) (v : V) (p : V × V) : Prop where
  left : p.1 ∈ S
  right : p.2 ∈ S
  vl : v ≠ p.1
  vr : v ≠ p.2
  lr : p.1 ≠ p.2
  spokes : c v p.1 ≠ c v p.2
  first : c v p.1 ≠ c p.1 p.2
  second : c v p.2 ≠ c p.1 p.2

end Rainbow
