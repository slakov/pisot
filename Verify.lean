import Pisot
import Pisot.SanityChecks

example : Pisot.PisotConjecture := Pisot.pisot
example : Pisot.TransposedEstimate := Pisot.transposedLetters

#print axioms Pisot.pisot
#print axioms Pisot.transposedLetters
